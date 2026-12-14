module

public import SFM.BucketSearch
public import SFM.BucketGrid

/-!
# Finite choices and oracle reads for the absolute pilot

These are query programs, with no access to the table except at an explicit
query. The uniform choice is implemented by a sequence of binary coins.
The expectation identities below hold for every test of the output.
-/

@[expose] public section

namespace SFM.Bucket

open Finset SignBase SampleGrid SampleGrid.Program

noncomputable section

variable {α β γ Ω : Type*}

def uniformList (fallback : γ) (k : Ω → Program α γ) : List Ω → Program α γ
  | [] => .done fallback
  | w :: l =>
    .toss (fraction 1 (l.length + 1)) (fraction_valid _ _) (k w) (uniformList fallback k l)

def uniform [Fintype Ω] (fallback : γ) (k : Ω → Program α γ) : Program α γ :=
  uniformList fallback k univ.toList

private theorem mean_uniformList [DecidableEq Ω] (f : Finset α → ℝ) (g : γ → ℝ) (fallback : γ)
    (k : Ω → Program α γ) {l : List Ω} (hl : l.Nodup) :
    (l.length : ℝ) * mean f g (uniformList fallback k l) = ∑ w ∈ l.toFinset, mean f g (k w) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    obtain ⟨hw, hn⟩ := List.nodup_cons.mp hl
    have ht : ((l.length : ℝ) + 1) * fraction 1 (l.length + 1) = 1 :=
      mass_mul_fraction zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have hs : ((l.length : ℝ) + 1) * (1 - fraction 1 (l.length + 1)) = l.length := by
      rw [mul_sub, ht, mul_one, add_sub_cancel_right]
    rw [List.length_cons, Nat.cast_succ, uniformList, mean, List.toFinset_cons,
      sum_insert (by simpa using hw), mul_add, ← mul_assoc, ← mul_assoc, ht, hs, one_mul, ih hn]

theorem mean_uniform [Fintype Ω] [Nonempty Ω] (f : Finset α → ℝ) (g : γ → ℝ)
    (fallback : γ) (k : Ω → Program α γ) :
    mean f g (uniform fallback k) = avg (fun w => mean f g (k w)) := by
  classical
  have h := mean_uniformList f g fallback k (nodup_toList (univ : Finset Ω))
  rw [length_toList, card_univ, toList_toFinset] at h
  have hc : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [uniform, avg, ← h, mul_div_cancel_left₀ _ hc.ne']

/-- If only one label can contribute to a tested continuation, its proposal
probability factors out. The other branches include the failure outcome. -/
theorem mean_single [DecidableEq α] (f : Finset α → ℝ) (g : γ → ℝ)
    (k : Option α → Program α γ) (i : α) (p : Program α (Option α))
    (hn : mean f g (k none) = 0) (hz : ∀ j, j ≠ i → mean f g (k (some j)) = 0) :
    mean f g (bind k p) =
      mean f (fun o => if o = some i then 1 else 0) p * mean f g (k (some i)) := by
  induction p with
  | done o =>
    cases o with
    | none => simp [Program.bind, mean, hn]
    | some j =>
      by_cases hj : j = i
      · simp [Program.bind, mean, hj]
      · simp [Program.bind, mean, hj, hz j hj]
  | ask S l ih => exact ih _
  | toss p hp l r il ir => rw [Program.bind, mean, mean, il, ir]; ring

variable [Fintype α] {m : ℕ}

def readInterval (r : α ↪ ℕ) (B : α → Fin m) (k : Fin m) (a z : ℕ) : Program α ℝ :=
  .ask (initial r B k z) fun x => .ask (initial r B k a) fun y => .done (x - y)

theorem mean_interval (f : Finset α → ℝ) (g : ℝ → ℝ) (r : α ↪ ℕ)
    (B : α → Fin m) (k : Fin m) (a z : ℕ) :
    mean f g (readInterval r B k a z) = g (readBlock r f B k a z) := rfl

def search (r : α ↪ ℕ) (B : α → Fin m) (k : Fin m) : ℕ → ℕ → Program α (Option α)
  | 0, a =>
    .done (if h : (block r B k a (a + 1)).Nonempty then some h.choose else none)
  | d + 1, a =>
    bind (fun x => bind (fun y =>
      if |x| ≥ |y| then search r B k d a else search r B k d (a + 2 ^ d))
      (readInterval r B k (a + 2 ^ d) (a + 2 ^ (d + 1))))
      (readInterval r B k a (a + 2 ^ d))

theorem mean_search (f : Finset α → ℝ) (g : Option α → ℝ) (r : α ↪ ℕ)
    (B : α → Fin m) (k : Fin m) (d a : ℕ) :
    mean f g (search r B k d a) = g (locate r f B k d a) := by
  induction d generalizing a with
  | zero => rw [search, mean, locate]
  | succ d ih =>
    rw [search, mean_bind, mean_interval, mean_bind, mean_interval, locate]
    split <;> exact ih _

variable [DecidableEq α] [LinearOrder β]

def readPrice (s : α ↪ β) (i : α) : Program α ℝ :=
  let P := univ.filter fun j => s j < s i
  .ask (insert i P) fun x => .ask P fun y => .done (x - y)

theorem mean_price (f : Finset α → ℝ) (g : ℝ → ℝ) (s : α ↪ β) (i : α) :
    mean f g (readPrice s i) = g (greedyOn s f univ i) := rfl

def readChange (r : α ↪ ℕ) (s : α ↪ β) (i : α) : Program α ℝ :=
  bind (fun v => bind (fun y => .done |v - y|) (readPrice r i)) (readPrice s i)

theorem mean_change (f : Finset α → ℝ) (g : ℝ → ℝ) (r : α ↪ ℕ) (s : α ↪ β) (i : α) :
    mean f g (readChange r s i) = g |greedyOn s f univ i - greedyOn r f univ i| := by
  rw [readChange, mean_bind, mean_price, mean_bind, mean_price, mean]

/-- Two marginal reads per pass recover the full incident mass. -/
def readIncident (r : α ↪ ℕ) (s : α ↪ β) (i : α) : ℕ → Program α ℝ
  | 0 => .done 0
  | t + 1 =>
    let u := stage r s t
    let A := lowBit s t
    bind (fun z => bind (fun a => bind (fun b => .done (z + |a - b|))
      (readPrice (promote u Aᶜ) i)) (readPrice (promote u A) i)) (readIncident r s i t)

theorem mean_incident (f : Finset α → ℝ) (g : ℝ → ℝ) (r : α ↪ ℕ) (s : α ↪ β) (i : α) (L : ℕ) :
    mean f g (readIncident r s i L) = g (incident r s f L i) := by
  induction L generalizing g with
  | zero => simp [readIncident, mean, incident]
  | succ t ih =>
    simp only [readIncident, mean_bind, ih, mean_price, mean, incident, sum_range_succ, endpoint]

def reference (r : α ↪ ℕ) (f : Finset α → ℝ) : α → ℝ := greedyOn r f univ

/-- Test the missed-search event using a fresh independent assignment. -/
def retry (r : α ↪ ℕ) (L m : ℕ) (b : ℝ) (i : α) : Program α Bool :=
  uniform false fun B : α → Fin m =>
    bind (fun δ =>
      if δ ≤ b / 4 then
        bind (fun o => .done (decide (o ≠ some i))) (search r B (B i) L 0)
      else .done false) (readChange r (refineRank r B) i)

theorem mean_retry [NeZero m] (f : Finset α → ℝ) (g : Bool → ℝ)
    (r : α ↪ ℕ) (L : ℕ) (b : ℝ) (i : α) :
    mean f g (retry r L m b i) =
      failure r f (reference r f) L m b i * g true +
        (1 - failure r f (reference r f) L m b i) * g false := by
  rw [retry, mean_uniform, failure, ← avg_mul, ← avg_const (Ω := α → Fin m) 1,
    ← avg_sub, ← avg_mul, ← avg_add]
  congr 1
  funext B
  rw [mean_bind, mean_change]
  simp only [miss, prices, reference]
  split
  · next hd =>
    rw [mean_bind, mean_search, mean]
    by_cases ht : locate r f B (B i) L 0 = some i <;> simp [hd, ht]
  · next hd => simp [mean, hd]

end

end SFM.Bucket
