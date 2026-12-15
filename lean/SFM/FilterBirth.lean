module

public import SFM.InformationCost
public import SFM.EpochControl

/-!
# Safety of the ordinary birth checks

The count of actual disagreements is monotone, even as the ordinary
posterior changes. Each registered edge is charged at the law in its own
slot. No union bound over births, over possible matchings, or over bit
assignments is used.
-/

@[expose] public section
namespace SFM.FilterBirth
open Finset Movement Resample Information Ticks Budget InformationCost
open scoped Classical
noncomputable section

variable {Ω T L : Type*} [Fintype Ω] {H : History Ω T}
    {X : L → Ω → Bool} {N : ℕ} {d : ℝ} (J : Journal H X N d)

/-- A hit is a registration that crosses the true cut at its time of
insertion. Flag updates, even nondefault ones, are ignored. -/
def hit (t : ℕ) (a : Ω) : Prop :=
  ∃ i j, J.edge t a = some (i,j) ∧ X i a ≠ X j a

def count (t : ℕ) (a : Ω) := (Crossing.crossing (fun i => X i a) (J.edges a t) : ℝ)

theorem count_succ (t : ℕ) (a : Ω) :
    count J (t+1) a = count J t a + flag (hit J t) a := by
  unfold count Crossing.crossing
  rw [Journal.edges]
  cases he : J.edge t a with
  | none => simp [flag, hit, he]
  | some ij =>
    rcases ij with ⟨i,j⟩
    by_cases hx : X i a = X j a <;>
      simp [hit, flag, he, Crossing.edgeSum, hx, add_comm]

theorem count_mono (a : Ω) : Monotone (fun t => count J t a) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [count_succ]
  exact le_add_of_nonneg_right (by unfold flag; split <;> simp)

theorem count_eq (t : ℕ) (a : Ω) :
    count J t a = ∑ i ∈ range t, flag (hit J i) a := by
  induction t with
  | zero => simp [count, Journal.edges, Crossing.crossing, Crossing.edgeSum]
  | succ t ih => rw [count_succ, ih, sum_range_succ]

theorem rare (t : ℕ) (ht : t < N) (a : Ω) (ha : 0 < H.μ.p a) :
    prob (kernel H.μ (H.info (t+1)) a) (hit J t) ≤
      d * flag (fun b => J.edge t b ≠ none) a := by
  have hm (b : Ω) (hb : 0 < kernel H.μ (H.info (t+1)) a b) :
      J.edge t b = J.edge t a := by
    apply J.known
    by_contra hn
    simp [kernel, hn] at hb
  cases he : J.edge t a with
  | none =>
    simp only [he, ne_eq, not_true_eq_false, flag, ite_false, mul_zero]
    apply le_of_eq
    apply sum_eq_zero
    intro b _
    rcases (kernel_nonneg H.μ (H.info (t+1)) a b).eq_or_lt with h | h
    · simp [← h]
    simp [flag, hit, hm b h, he]
  | some ij =>
    rcases ij with ⟨i,j⟩
    rw [flag, ite_eq_left (show J.edge t a ≠ none by simp [he]), mul_one]
    refine le_trans (le_of_eq ?_) (J.rare t ht a ha i j he)
    unfold prob
    refine sum_congr rfl fun b _ => ?_
    rcases (kernel_nonneg H.μ (H.info (t+1)) a b).eq_or_lt with h | h
    · simp [← h]
    simp [flag, hit, hm b h, he]

theorem expected : avg H.μ (count J N) ≤ d * avg H.μ J.registrations := by
  have ht (t : ℕ) (ht : t ∈ range N) := avg_mono H.μ (rare J t (mem_range.mp ht))
  simp only [avg_prob, avg_scale] at ht
  have h := sum_le_sum ht
  rw [← mul_sum] at h
  simpa only [avg, count_eq, Journal.registrations, mul_sum, prob,
    sum_comm (s := univ) (t := range N)] using h

/-- The final graph includes the slot, if any, which terminated the run. -/
def failed (B : ℝ) (a : Ω) : Prop :=
  ∃ t, t ≤ N ∧ B * d < count J t a

theorem markov {B : ℝ} (hd : 0 < d) :
    B * prob H.μ.p (failed J B) ≤ avg H.μ J.registrations := by
  apply le_of_mul_le_mul_left _ hd
  apply le_trans _ (expected J)
  change d * (B * avg H.μ (flag (failed J B))) ≤ _
  rw [← mul_assoc, mul_comm d, ← avg_scale]
  apply avg_mono
  intro a _
  by_cases h : failed J B a
  · rw [flag, ite_eq_left h, mul_one]
    obtain ⟨t, ht, hb⟩ := h
    exact hb.le.trans (count_mono J a ht)
  · rw [flag, ite_eq_right h, mul_zero]
    exact Nat.cast_nonneg _

theorem at_visit {B : ℝ} {a : Ω} (h : ¬failed J B a) {t : ℕ} (ht : t ≤ N) :
    count J t a ≤ B * d := le_of_not_gt fun hh => h ⟨t, ht, hh⟩

section
variable [DecidableEq L]

/-- One successful check simultaneously controls all eligible matchings. -/
theorem matchings {B : ℝ} {a : Ω} (h : ¬failed J B a) {t : ℕ} (ht : t ≤ N)
    {V : Finset L} {G : L → L → Prop} (hc : Crossing.Covers V G (J.edges a t))
    (M : List (L × L)) (hm : Crossing.Matching V M) (hg : Crossing.Uses G M) :
    (Crossing.crossing (fun i => X i a) M : ℝ) ≤ B * d :=
  (Nat.cast_le.mpr (hc.matching (fun i => X i a) hm hg)).trans (at_visit J h ht)

/-- Fixed-bit comparisons use their own list with one occurrence per
approaching label. -/
theorem fixed_bit {B : ℝ} {a : Ω} (h : ¬failed J B a) {t : ℕ} (ht : t ≤ N)
    (z : L) (V : Finset L) (hc : ∀ i ∈ V, (i,z) ∈ J.edges a t) :
    ((V.filter (fun i => X i a ≠ X z a)).card : ℝ) ≤ B * d := by
  apply le_trans _ (at_visit J h ht)
  apply Nat.cast_le.mpr
  rw [← Crossing.filter_crossing_length]
  let R := (J.edges a t).filter (fun e => decide (X e.1 a ≠ X e.2 a))
  have hh : V.filter (fun i => X i a ≠ X z a) ⊆ (R.map Prod.fst).toFinset := by
    intro i hi
    obtain ⟨hi, hx⟩ := mem_filter.mp hi
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨(i,z), List.mem_filter.mpr ⟨hc i hi, decide_eq_true hx⟩, rfl⟩)
  exact (card_le_card hh).trans ((List.toFinset_card_le _).trans (by simp [R]))

end

variable [Fintype L]

theorem fixed_registrations (hn : ∀ a, 0 < H.μ.p a →
    ((J.edges a N).map Prod.fst).Nodup) :
    avg H.μ J.registrations ≤ Fintype.card L := by
  rw [← avg_const H.μ (Fintype.card L : ℝ)]
  apply avg_mono
  intro a ha
  unfold Journal.registrations
  rw [← J.length_eq]
  apply Nat.cast_le.mpr
  have hh := card_le_univ ((J.edges a N).map Prod.fst).toFinset
  rwa [List.toFinset_card_of_nodup (hn a ha), List.length_map] at hh


variable {s : Scale} {n C : ℕ}
    (graphs : ∀ l : Levels n, Journal H X N (unit l))
    (stars : Bool → ∀ l : Levels n, Journal H X N (unit l))

def bound (s : Scale) := s.p 32000003

def failedAny (s : Scale) (a : Ω) : Prop :=
  ∃ l ∈ univ, failed (graphs l) (bound s) a ∨
    failed (stars false l) (bound s) a ∨ failed (stars true l) (bound s) a

theorem check_cost (s : Scale)
    (hg : ∀ l a, 0 < H.μ.p a → Crossing.History univ ((graphs l).edges a N))
    (hf : ∀ z l a, 0 < H.μ.p a → (((stars z l).edges a N).map Prod.fst).Nodup) :
    bound s * prob H.μ.p (failedAny graphs stars s) ≤
      (Fintype.card (Levels n) : ℝ) * (Journal.size L + 2 * Fintype.card L) := by
  let e := fun l a => failed (graphs l) (bound s) a ∨
    failed (stars false l) (bound s) a ∨ failed (stars true l) (bound s) a
  have hb : 0 ≤ bound s := s.nn _
  refine (mul_le_mul_of_nonneg_left (Exclusion.union_le H.μ univ e) hb).trans ?_
  rw [mul_sum]
  suffices ∀ l ∈ (univ : Finset (Levels n)), bound s * prob H.μ.p (e l) ≤
      Journal.size L + 2 * Fintype.card L by
    simpa only [sum_const, card_univ, nsmul_eq_mul] using sum_le_sum this
  intro l _
  have hu := unit_pos l
  have hmain := (markov (graphs l) (B := bound s) hu).trans
    ((graphs l).registration_bound (hg l))
  have hfix (z) := (markov (stars z l) (B := bound s) hu).trans
    (fixed_registrations _ (hf z l))
  let f := fun z => failed (stars z l) (bound s)
  have h₁ := Epoch.split_event H.μ (e l) (failed (graphs l) (bound s))
    (fun a => f false a ∨ f true a) (fun _ h => h)
  have h₂ := Epoch.split_event H.μ (fun a => f false a ∨ f true a) (f false) (f true)
    (fun _ h => h)
  refine (mul_le_mul_of_nonneg_left
    (h₁.trans (add_le_add le_rfl h₂)) hb).trans ?_
  rw [mul_add, mul_add, two_mul]
  exact add_le_add hmain (add_le_add (hfix false) (hfix true))

theorem union_cost (F : Bounds s L n C N) :
    (Fintype.card (Levels n) : ℝ) * (Journal.size L + 2 * Fintype.card L) ≤
      s.p 32000001 := by
  have hc : (Fintype.card L : ℝ) ≤ 2 * s.n := by rw [F.actual]; exact_mod_cast F.labels
  have hz := F.n_pos
  have hlog := label_log_le (C := C) F.positive F.labels
  have hsize : Journal.size L ≤ 8 * s.n * logs n C := by
    unfold Journal.size
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4)) hlog
      (by positivity) (by positivity)).trans_eq (by ring)
  have hl : 1 ≤ logs n C := logs_ge F.positive
  have hx : 0 ≤ logs n C := by linarith
  have h1 : Journal.size L + 2 * Fintype.card L ≤ 12 * s.n * logs n C := by
    linarith [mul_le_mul_of_nonneg_left hl hz.le]
  refine (mul_le_mul (levels_le (C := C) F.positive) h1
    (by unfold Journal.size; positivity) hx).trans ?_
  have h3 : 12 * logs n C ^ 2 ≤ 14 * logs n C ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (logs n C))]
  have h := mul_le_mul_of_nonneg_left (h3.trans F.large) hz.le
  rw [← s.unit, s.mul, show (32000000:ℤ) + 1 = 32000001 by decide] at h
  rw [← s.unit]
  linarith only [h]

/-- A single vanishing virtual error allowance controls all ordinary
birth checks together, including any check at the final observation. -/
theorem safety (F : Bounds s L n C N)
    (hg : ∀ l a, 0 < H.μ.p a → Crossing.History univ ((graphs l).edges a N))
    (hf : ∀ z l a, 0 < H.μ.p a → (((stars z l).edges a N).map Prod.fst).Nodup) :
    prob H.μ.p (failedAny graphs stars s) ≤ s.p (-2) := by
  apply le_of_mul_le_mul_left _ (s.positive 32000003)
  rw [s.mul]
  exact (check_cost graphs stars s hg hf).trans (union_cost F)

end
end SFM.FilterBirth
