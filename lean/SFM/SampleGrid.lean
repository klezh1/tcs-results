module

public import SFM.Interleave
public import Mathlib.Data.Nat.Log

/-!
# Sampling a cell by balanced four-corner queries

A program sees the real table only at its explicit query nodes. Binary choices
use probabilities in the unit interval. The resource bound holds on every path,
including paths with zero probability and arbitrary replies to all queries.

The sampler first asks for the whole mass. At each bisection it asks only for
the first child's mass and subtracts it to find the second child's mass. A
mass-weighted expectation invariant avoids conditioning on zero-mass events.
The final law applies to arbitrary tests and, for distinct labels on each side,
to every individual cell with its two strict prefixes.
-/

@[expose] public section

noncomputable section

namespace SFM.SampleGrid

open Finset Interleave

variable {α β ι : Type*}

/-- A decision tree with oracle queries and adaptive Bernoulli choices. -/
inductive Program (α β : Type*) where
  | done (result : β)
  | ask (query : Finset α) (next : ℝ → Program α β)
  | toss (p : ℝ) (valid : 0 ≤ p ∧ p ≤ 1) (left right : Program α β)

namespace Program

/-- Expectation of a test on the output for a fixed input table. -/
def mean (f : Finset α → ℝ) (g : β → ℝ) : Program α β → ℝ
  | .done x => g x
  | .ask s k => mean f g (k (f s))
  | .toss p _ l r => p * mean f g l + (1 - p) * mean f g r

/-- Worst-case numbers of oracle queries and binary choices respectively.
The bound has to hold for every real oracle reply. -/
def costBound (q b : ℕ) : Program α β → Prop
  | .done _ => True
  | .ask _ k => 0 < q ∧ ∀ x : ℝ, costBound (q - 1) b (k x)
  | .toss _ _ l r => 0 < b ∧ costBound q (b - 1) l ∧ costBound q (b - 1) r

theorem mean_one (f : Finset α → ℝ) (s : Program α β) :
    mean f (fun _ ↦ 1) s = 1 := by
  induction s with
  | done => rfl
  | ask S k ih => exact ih (f S)
  | toss p hp l r ihl ihr => rw [mean, ihl, ihr]; ring

theorem mean_nonneg (f : Finset α → ℝ) {g : β → ℝ} (hg : ∀ x, 0 ≤ g x) (s : Program α β) :
    0 ≤ mean f g s := by
  induction s with
  | done x => exact hg x
  | ask S k ih => exact ih (f S)
  | toss p hp l r ihl ihr =>
    exact add_nonneg (mul_nonneg hp.1 ihl) (mul_nonneg (sub_nonneg.mpr hp.2) ihr)

variable {γ : Type*}

/-- Continue a program adaptively using its realized output. -/
def bind (k : β → Program α γ) : Program α β → Program α γ
  | .done x => k x
  | .ask s j => .ask s fun x ↦ bind k (j x)
  | .toss p h l r => .toss p h (bind k l) (bind k r)

theorem mean_bind (f : Finset α → ℝ) (g : γ → ℝ) (k : β → Program α γ) (s : Program α β) :
    mean f g (bind k s) = mean f (fun x ↦ mean f g (k x)) s := by
  induction s with
  | done => rfl
  | ask S j ih => rw [bind, mean, mean, ih]
  | toss p hp l r ihl ihr => rw [bind, mean, mean, ihl, ihr]

theorem costBound_mono {s : Program α β} {q b q' b' : ℕ}
    (h : costBound q b s) (hq : q ≤ q') (hb : b ≤ b') : costBound q' b' s := by
  induction s generalizing q b q' b' with
  | done => exact True.intro
  | ask S k ih =>
    rw [costBound] at h ⊢
    exact ⟨lt_of_lt_of_le h.1 hq, fun x ↦ ih x (h.2 x) (Nat.sub_le_sub_right hq 1) hb⟩
  | toss p hp l r ihl ihr =>
    rw [costBound] at h ⊢
    exact ⟨lt_of_lt_of_le h.1 hb, ihl h.2.1 hq (Nat.sub_le_sub_right hb 1),
      ihr h.2.2 hq (Nat.sub_le_sub_right hb 1)⟩

theorem costBound_bind {k : β → Program α γ} {s : Program α β} {q b q' b' : ℕ}
    (h : costBound q b s) (hk : ∀ x, costBound q' b' (k x)) :
    costBound (q + q') (b + b') (bind k s) := by
  induction s generalizing q b with
  | done x => exact costBound_mono (hk x) (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  | ask S j ih =>
    rw [costBound] at h
    rw [bind, costBound, Nat.sub_add_comm h.1]
    exact ⟨lt_of_lt_of_le h.1 (Nat.le_add_right _ _), fun x ↦ ih x (h.2 x)⟩
  | toss p hp l r ihl ihr =>
    rw [costBound] at h
    rw [bind, costBound, Nat.sub_add_comm h.1]
    exact ⟨lt_of_lt_of_le h.1 (Nat.le_add_right _ _), ihl h.2.1, ihr h.2.2⟩

variable [DecidableEq α]

/-- Read one rectangle with four queries, then pass the mass to a continuation. -/
def readMass (P U V : Finset α) (k : ℝ → Program α β) : Program α β :=
  .ask (P ∪ U) fun x ↦ .ask (P ∪ V) fun y ↦ .ask P fun z ↦ .ask (P ∪ U ∪ V) fun w ↦
    k (x + y - z - w)

theorem mean_readMass (f : Finset α → ℝ) (g : β → ℝ) (P U V : Finset α)
    (k : ℝ → Program α β) :
    mean f g (readMass P U V k) = mean f g (k (mass f P U V)) := by
  simp only [mean, readMass, mass]

theorem costBound_readMass {q b : ℕ} (P U V : Finset α) {k : ℝ → Program α β}
    (h : ∀ x, costBound q b (k x)) : costBound (q + 4) b (readMass P U V k) := by
  simp only [readMass, costBound]
  exact ⟨Nat.zero_lt_succ _, fun x ↦ ⟨Nat.zero_lt_succ _, fun y ↦
    ⟨Nat.zero_lt_succ _, fun z ↦ ⟨Nat.zero_lt_succ _, fun w ↦ h (x + y - z - w)⟩⟩⟩⟩

/-- Clipping makes the choice legal even on inconsistent replies. It has no
effect at a positive-mass node of a submodular input. -/
def fraction (x m : ℝ) : ℝ := max 0 (min 1 (x / m))

theorem fraction_valid (x m : ℝ) : 0 ≤ fraction x m ∧ fraction x m ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem mass_mul_fraction {x m : ℝ} (hx : 0 ≤ x) (hm : x ≤ m) :
    m * fraction x m = x := by
  rcases (hx.trans hm).eq_or_lt with h | h
  · have hx' := le_antisymm (hm.trans h.ge) hx
    rw [← h, zero_mul, hx']
  rw [fraction, min_eq_right ((div_le_one h).mpr hm),
    max_eq_right (div_nonneg hx h.le), mul_div_cancel₀ _ h.ne']

/-- The left child is the newly queried rectangle, the right child its remainder. -/
def chooseChild (P U V : Finset α) (l r : ℝ → Program α β) (m : ℝ) : Program α β :=
  readMass P U V fun x ↦ .toss (fraction x m) (fraction_valid x m) (l x) (r (m - x))

theorem costBound_chooseChild {q b : ℕ} (P U V : Finset α) {l r : ℝ → Program α β}
    (hl : ∀ x, costBound q b (l x)) (hr : ∀ x, costBound q b (r x)) (m : ℝ) :
    costBound (q + 4) (b + 1) (chooseChild P U V l r m) := by
  unfold chooseChild
  refine costBound_readMass _ _ _ ?_
  intro x
  rw [costBound]
  exact ⟨Nat.zero_lt_succ _, hl x, hr (m - x)⟩

/-- The weighted law composes also when one or both children have zero mass. -/
theorem mean_chooseChild (f : Finset α → ℝ) (g : β → ℝ) {P U V : Finset α}
    (l r : ℝ → Program α β) {m y : ℝ} (hx : 0 ≤ mass f P U V) (hy : 0 ≤ y)
    (hm : m = mass f P U V + y) :
    m * mean f g (chooseChild P U V l r m) =
      mass f P U V * mean f g (l (mass f P U V)) + y * mean f g (r y) := by
  have hl := mass_mul_fraction hx (show mass f P U V ≤ m by rw [hm]; exact le_add_of_nonneg_right hy)
  have hr : m * (1 - fraction (mass f P U V) m) = y := by
    rw [mul_sub, mul_one, hl]; linarith only [hm]
  have he : m - mass f P U V = y := by linarith only [hm]
  rw [chooseChild, mean_readMass, mean, he, mul_add, ← mul_assoc, hl, ← mul_assoc, hr]

end Program

/-! ## The sampler -/

open Program

variable [DecidableEq α] (A : ι → Finset α)

/-- At depth zero each side has at most one index. Empty sides have zero mass. -/
def leaf : List ι → List ι → Program α (Option (ι × ι))
  | i :: _, j :: _ => .done (some (i, j))
  | _, _ => .done none

/-- Bisect columns while retaining the actual prefix in the right child. -/
def columns (P : Finset α) (u v : List ι) : ℕ → ℝ → Program α (Option (ι × ι))
  | 0, _ => leaf u v
  | d + 1, m =>
    let a := v.take (2 ^ d)
    let b := v.drop (2 ^ d)
    chooseChild P (cover A u) (cover A a)
      (columns P u a d) (columns (P ∪ cover A a) u b d) m

/-- Bisect rows before entering the column phase. -/
def rows (P : Finset α) (u v : List ι) (e : ℕ) : ℕ → ℝ → Program α (Option (ι × ι))
  | 0, m => columns A P u v e m
  | d + 1, m =>
    let a := u.take (2 ^ d)
    let b := u.drop (2 ^ d)
    chooseChild P (cover A a) (cover A v)
      (rows P a v e d) (rows (P ∪ cover A a) b v e d) m

/-- Sum of the two binary depths. -/
def depth (u v : List ι) : ℕ := Nat.clog 2 u.length + Nat.clog 2 v.length

/-- The complete program, including the initial mass query and the empty outcome. -/
def sample (P : Finset α) (u v : List ι) : Program α (Option (ι × ι)) :=
  readMass P (cover A u) (cover A v) fun m ↦
    if 0 < m then rows A P u v (Nat.clog 2 v.length) (Nat.clog 2 u.length) m else .done none

theorem columns_bound (P : Finset α) (u v : List ι) (d : ℕ) (m : ℝ) :
    costBound (4 * d) d (columns A P u v d m) := by
  induction d generalizing P v m with
  | zero => cases u <;> cases v <;> simp [columns, leaf, costBound]
  | succ d ih =>
    rw [columns, Nat.mul_succ]
    exact costBound_chooseChild _ _ _ (ih _ _) (ih _ _) m

theorem rows_bound (P : Finset α) (u v : List ι) (e d : ℕ) (m : ℝ) :
    costBound (4 * (d + e)) (d + e) (rows A P u v e d m) := by
  induction d generalizing P u m with
  | zero => rw [rows, Nat.zero_add]; exact columns_bound A _ _ _ _ _
  | succ d ih =>
    rw [rows, Nat.succ_add, Nat.mul_succ]
    exact costBound_chooseChild _ _ _ (ih _ _) (ih _ _) m

/-- Worst-case path costs, including the initial four queries. -/
theorem sample_bound (P : Finset α) (u v : List ι) :
    costBound (4 * depth u v + 4) (depth u v) (sample A P u v) := by
  unfold sample
  refine costBound_readMass _ _ _ ?_
  intro m
  split
  · exact rows_bound A _ _ _ _ _ _
  · exact True.intro

/-! ## Exact distribution -/

variable {f : Finset α → ℝ} (g : Option (ι × ι) → ℝ)

/-- Each leaf contributes its cell mass times the value of the output test. -/
def testedCell (f : Finset α → ℝ) (Q : Finset α) (i j : ι) : ℝ :=
  cell A f Q i j * g (some (i, j))

theorem leaf_law (f : Finset α → ℝ) (P : Finset α) {u v : List ι}
    (hu : u.length ≤ 1) (hv : v.length ≤ 1) :
    mass f P (cover A u) (cover A v) * mean f g (leaf u v) =
      grid A (testedCell A g f) P u v := by
  cases u with
  | nil => simp [cover]
  | cons i u =>
    have hu' : u = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at hu; omega)
    subst u
    cases v with
    | nil => simp [cover]
    | cons j v =>
      have hv' : v = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at hv; omega)
      subst v
      simp [cover, leaf, mean, grid, scan, testedCell, cell]

theorem split_lengths {d : ℕ} {u : List ι} (hu : u.length ≤ 2 ^ (d + 1)) :
    (u.take (2 ^ d)).length ≤ 2 ^ d ∧ (u.drop (2 ^ d)).length ≤ 2 ^ d := by
  rw [List.length_take, List.length_drop]
  rw [Nat.pow_succ] at hu
  exact ⟨min_le_left _ _, by omega⟩

theorem columns_law (hf : IsSubmodular f) (P : Finset α) {u v : List ι} {d : ℕ}
    (hu : u.length ≤ 1) (hv : v.length ≤ 2 ^ d)
    (hd : Disjoint (cover A u) (cover A v)) :
    let m := mass f P (cover A u) (cover A v)
    m * mean f g (columns A P u v d m) = grid A (testedCell A g f) P u v := by
  dsimp only
  induction d generalizing P v with
  | zero =>
    rw [columns]
    exact leaf_law A g f P hu (by simpa using hv)
  | succ d ih =>
    let a := v.take (2 ^ d)
    let b := v.drop (2 ^ d)
    have he : a ++ b = v := List.take_append_drop _ _
    obtain ⟨ha, hb⟩ := split_lengths hv
    rw [← he, cover_append, disjoint_union_right] at hd
    have hm : mass f P (cover A u) (cover A v) =
        mass f P (cover A u) (cover A a) + mass f (P ∪ cover A a) (cover A u) (cover A b) := by
      rw [← he, cover_append, mass_union_right]
    rw [columns, mean_chooseChild f g _ _ (mass_nonneg hf P hd.1) (mass_nonneg hf _ hd.2) hm,
      ih P ha hd.1, ih _ hb hd.2]
    exact (grid_append_right A _ P u a b).symm.trans (by rw [he])

theorem rows_law (hf : IsSubmodular f) (P : Finset α) {u v : List ι} {d e : ℕ}
    (hu : u.length ≤ 2 ^ d) (hv : v.length ≤ 2 ^ e)
    (hd : Disjoint (cover A u) (cover A v)) :
    let m := mass f P (cover A u) (cover A v)
    m * mean f g (rows A P u v e d m) = grid A (testedCell A g f) P u v := by
  dsimp only
  induction d generalizing P u with
  | zero =>
    rw [rows]
    exact columns_law A g hf P (by simpa using hu) hv hd
  | succ d ih =>
    let a := u.take (2 ^ d)
    let b := u.drop (2 ^ d)
    have he : a ++ b = u := List.take_append_drop _ _
    obtain ⟨ha, hb⟩ := split_lengths hu
    rw [← he, cover_append, disjoint_union_left] at hd
    have hm : mass f P (cover A u) (cover A v) =
        mass f P (cover A a) (cover A v) + mass f (P ∪ cover A a) (cover A b) (cover A v) := by
      rw [← he, cover_append, mass_union_left]
    rw [rows, mean_chooseChild f g _ _ (mass_nonneg hf P hd.1) (mass_nonneg hf _ hd.2) hm,
      ih P ha hd.1, ih _ hb hd.2]
    exact (grid_append_left A _ P a b v).symm.trans (by rw [he])

/-- At positive total mass the output law is exactly proportional to cell
mass. At zero total mass the sampler returns `none`, even for empty lists. -/
theorem sample_law (hf : IsSubmodular f) (P : Finset α) {u v : List ι}
    (hd : Disjoint (cover A u) (cover A v)) :
    let m := mass f P (cover A u) (cover A v)
    mean f g (sample A P u v) =
      if 0 < m then grid A (testedCell A g f) P u v / m else g none := by
  dsimp only
  rw [sample, mean_readMass]
  split
  · rename_i hm
    rw [eq_div_iff hm.ne', mul_comm]
    exact rows_law A g hf P (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _) hd
  · exact rfl

theorem sample_none (hf : IsSubmodular f) (P : Finset α) {u v : List ι}
    (hd : Disjoint (cover A u) (cover A v)) :
    mean f (fun x ↦ if x.isNone then 1 else 0) (sample A P u v) =
      if mass f P (cover A u) (cover A v) = 0 then 1 else 0 := by
  rw [sample_law A _ hf P hd]
  have hz : grid A (testedCell A (fun x ↦ if x.isNone then 1 else 0) f) P u v = 0 :=
    grid_eq_zero A P fun _ _ _ _ _ ↦ by simp [testedCell]
  rcases (mass_nonneg hf P hd).eq_or_lt with h | h
  · simp [← h]
  · rw [hz]
    simp [h, h.ne']

section Indexed

variable [DecidableEq ι]

/-- Indicator of the selected row and column lists. -/
def inside (u v : List ι) : Option (ι × ι) → ℝ
  | none => 0
  | some (i, j) => if i ∈ u ∧ j ∈ v then 1 else 0

/-- The event of falling in a given contiguous subrectangle has the ratio of
the two four-corner masses as its probability. At zero total mass both sides
are zero, using the real division convention on the right. -/
theorem sample_subrectangle (hf : IsSubmodular f) (P : Finset α)
    {a u b c v d : List ι} (hu : (a ++ u ++ b).Nodup) (hv : (c ++ v ++ d).Nodup)
    (hd : Disjoint (cover A (a ++ u ++ b)) (cover A (c ++ v ++ d))) :
    mean f (inside u v) (sample A P (a ++ u ++ b) (c ++ v ++ d)) =
      mass f (P ∪ cover A a ∪ cover A c) (cover A u) (cover A v) /
        mass f P (cover A (a ++ u ++ b)) (cover A (c ++ v ++ d)) := by
  rw [sample_law A _ hf P hd]
  rcases (mass_nonneg hf P hd).eq_or_lt with h | h
  · rw [← h]
    simp [inside]
  rw [ite_eq_left h, ← subrectangle_mass A f P hu hv]
  congr 1
  refine grid_congr A P ?_
  intro Q i _ j _
  by_cases hi : i ∈ u <;> by_cases hj : j ∈ v <;> simp [testedCell, inside, hi, hj]

/-- In particular every individual output has the cell law at its actual
strict prefixes. The index on each side can stand for an entire atom. -/
theorem sample_cell (hf : IsSubmodular f) (P : Finset α)
    {a b c d : List ι} (i j : ι) (hu : (a ++ i :: b).Nodup) (hv : (c ++ j :: d).Nodup)
    (hd : Disjoint (cover A (a ++ i :: b)) (cover A (c ++ j :: d))) :
    mean f (fun x ↦ if x = some (i, j) then 1 else 0) (sample A P (a ++ i :: b) (c ++ j :: d)) =
      cell A f (P ∪ cover A a ∪ cover A c) i j /
        mass f P (cover A (a ++ i :: b)) (cover A (c ++ j :: d)) := by
  have he : (fun x ↦ if x = some (i, j) then (1 : ℝ) else 0) = inside [i] [j] := by
    funext x
    rcases x with _ | ⟨x, y⟩ <;> simp [inside]
  rw [he]
  have h := sample_subrectangle A hf P (a := a) (u := [i]) (b := b) (c := c) (v := [j]) (d := d)
    (by simpa using hu) (by simpa using hv) (by simpa using hd)
  simpa only [List.append_assoc, List.singleton_append, cover, union_empty, cell] using h

end Indexed

/-! ## Refining the selected atoms -/

/-- Multiplication by total mass removes the normalization, also at zero mass. -/
theorem sample_scaled (hf : IsSubmodular f) (P : Finset α) {u v : List ι}
    (hd : Disjoint (cover A u) (cover A v)) :
    mass f P (cover A u) (cover A v) * mean f g (sample A P u v) =
      grid A (testedCell A g f) P u v := by
  have h := rows_law A g hf P (Nat.le_pow_clog (b := 2) (by decide) u.length)
    (Nat.le_pow_clog (b := 2) (by decide) v.length) hd
  rw [sample, mean_readMass]
  split
  · exact h
  · rename_i hn
    have hz := le_antisymm (le_of_not_gt hn) (mass_nonneg hf P hd)
    dsimp only at h
    rw [hz, zero_mul] at h ⊢
    exact h

variable {κ : Type*} (B : κ → Finset α) (pieces : ι → List κ)

theorem cover_flatMap (h : ∀ i, cover B (pieces i) = A i) (u : List ι) :
    cover B (u.flatMap pieces) = cover A u := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.flatMap_cons, cover_append, h, ih, cover]

/-- The fully expanded grid can be summed by first grouping its cells
according to the two containing atoms. -/
theorem grid_flatMap (h : ∀ i, cover B (pieces i) = A i) (H : Finset α → κ → κ → ℝ)
    (P : Finset α) (u v : List ι) :
    grid B H P (u.flatMap pieces) (v.flatMap pieces) =
      grid A (fun Q i j ↦ grid B H Q (pieces i) (pieces j)) P u v := by
  induction u generalizing P with
  | nil => simp
  | cons i u ih =>
    rw [List.flatMap_cons, grid_append_left, ih, h, grid_cons_left]
    congr 1
    clear ih
    induction v generalizing P with
    | nil => simp [scan]
    | cons j v ihv => rw [List.flatMap_cons, grid_append_right, ihv, h, scan]

variable [DecidableEq ι]

/-- Recover a sampled label's strict prefix from its public side order. -/
def before : List ι → ι → Finset α
  | [], _ => ∅
  | i :: u, j => if i = j then ∅ else A i ∪ before u j

theorem scan_congr_before {u : List ι} (hu : u.Nodup) {F G : Finset α → ι → ℝ} (P : Finset α)
    (h : ∀ i ∈ u, F (P ∪ before A u i) i = G (P ∪ before A u i) i) :
    scan A F P u = scan A G P u := by
  induction u generalizing P with
  | nil => rfl
  | cons i u ih =>
    obtain ⟨hi, hu⟩ := List.nodup_cons.mp hu
    rw [scan, scan]
    congr 1
    · simpa [before] using h i List.mem_cons_self
    · refine ih hu _ ?_
      intro j hj
      have hij : i ≠ j := by rintro rfl; exact hi hj
      simpa only [before, ite_eq_right hij, union_assoc] using h j (List.mem_cons_of_mem _ hj)

/-- Ask for a coarse cell and then query just its refinement. The preliminary
membership check keeps even arbitrary continuations inside the cost bound. -/
def refineCell (P : Finset α) (u v : List ι) : Option (ι × ι) → Program α (Option (κ × κ))
  | none => .done none
  | some (i, j) =>
    if i ∈ u ∧ j ∈ v then
      sample B (P ∪ before A u i ∪ before A v j) (pieces i) (pieces j)
    else .done none

def refineSample (P : Finset α) (u v : List ι) : Program α (Option (κ × κ)) :=
  bind (refineCell A B pieces P u v) (sample A P u v)

theorem refineSample_bound (P : Finset α) {u v : List ι} {d : ℕ}
    (h : ∀ i ∈ u, ∀ j ∈ v, depth (pieces i) (pieces j) ≤ d) :
    costBound (4 * (depth u v + d) + 8) (depth u v + d) (refineSample A B pieces P u v) := by
  rw [show 4 * (depth u v + d) + 8 = (4 * depth u v + 4) + (4 * d + 4) by omega]
  refine costBound_bind (sample_bound A P u v) ?_
  rintro (_ | ⟨i, j⟩)
  · exact True.intro
  rw [refineCell]
  split
  · rename_i he
    have hd := h i he.1 j he.2
    exact costBound_mono (sample_bound B _ _ _) (by omega) hd
  · exact True.intro

/-- Sampling the coarse grid and expanding only the chosen pair has exactly
the same output law as sampling the fully expanded grid. -/
theorem refineSample_law (h : ∀ i, cover B (pieces i) = A i) (hf : IsSubmodular f)
    (g : Option (κ × κ) → ℝ) (P : Finset α) {u v : List ι} (hu : u.Nodup) (hv : v.Nodup)
    (hd : Disjoint (cover A u) (cover A v)) :
    mean f g (refineSample A B pieces P u v) =
      mean f g (sample B P (u.flatMap pieces) (v.flatMap pieces)) := by
  have hd' : Disjoint (cover B (u.flatMap pieces)) (cover B (v.flatMap pieces)) := by
    rw [cover_flatMap A B pieces h, cover_flatMap A B pieces h]
    exact hd
  rw [refineSample, mean_bind, sample_law A _ hf P hd, sample_law B g hf P hd',
    cover_flatMap A B pieces h, cover_flatMap A B pieces h, grid_flatMap A B pieces h]
  split
  · congr 1
    unfold grid
    refine scan_congr_before A hu P ?_
    intro i hi
    refine scan_congr_before A hv _ ?_
    intro j hj
    have hdij : Disjoint (cover B (pieces i)) (cover B (pieces j)) := by
      rw [h, h]
      exact hd.mono (atom_subset_cover A hi) (atom_subset_cover A hj)
    simp only [testedCell, cell, refineCell, ite_eq_left (And.intro hi hj)]
    have he := sample_scaled B g hf (P ∪ before A u i ∪ before A v j) hdij
    rw [h, h] at he
    exact he
  · rfl

end SFM.SampleGrid

end
