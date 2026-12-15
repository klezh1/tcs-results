module
public import SFM.PriceTransportMixture
public import SFM.SampleGrid

/-!
# One measured sorting pass

The program samples the full cut. We keep its cell precisely when it is
an inversion of two labels inside one of the current parents. Thus one
measurement of the whole cut pays for all simultaneous parent splits.
The result concerns true greedy prices, tested against the indicator of
any chosen output coordinate. Multiple labels may have the same image.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset Slab SlabSlack Interleave SampleGrid SampleGrid.Program
open scoped Classical
noncomputable section

variable {Ω I α ι K : Type*}

/-- Probability of each actual return value of a finite-output query program. -/
def law (f : Finset α → ℝ) (p : Program α K) (z : K) :=
  mean f (fun k => if k = z then 1 else 0) p

theorem law_nonneg (f : Finset α → ℝ) (p : Program α K) (z : K) : 0 ≤ law f p z := by
  exact mean_nonneg _ (fun _ => by split <;> simp) _

theorem law_mean [Fintype K] (f : Finset α → ℝ) (p : Program α K) (g : K → ℝ) :
    ∑ z, law f p z * g z = mean f g p := by
  induction p with
  | done k => simp [law, mean]
  | ask s p ih => exact ih (f s)
  | toss a h l r il ir =>
    unfold law at *
    simp only [mean, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, il, ir]

theorem law_sum [Fintype K] (f : Finset α → ℝ) (p : Program α K) : ∑ z, law f p z = 1 := by
  simpa only [mul_one, mean_one] using law_mean f p (fun _ => 1)

namespace Pass
variable [DecidableEq ι] [DecidableEq α]

/-- A parent is one consecutive group of the current order. -/
def takeCell : List (List ι) → ι → ι → Prop
  | [], _, _ => False
  | w :: ws, i, j =>
    if i ∈ w then j ∈ w ∧ w.idxOf j < w.idxOf i
    else j ∉ w ∧ takeCell ws i j

omit [DecidableEq α] in
theorem same_parent {ws : List (List ι)} {i j : ι} (h : takeCell ws i j) :
    ∃ w ∈ ws, i ∈ w ∧ j ∈ w := by
  induction ws with
  | nil => exact h.elim
  | cons w ws ih =>
    rw [takeCell] at h
    split at h
    · rename_i hi
      exact ⟨w, List.mem_cons_self, hi, h.1⟩
    · obtain ⟨v, hv, hh⟩ := ih h.2
      exact ⟨v, List.mem_cons_of_mem w hv, hh⟩

omit [DecidableEq α] in
theorem within_eq (H : Finset α → ι → ι → ℝ) (ws : List (List ι))
    (Q : Finset α) (i j : ι) :
    within H ws Q i j = if takeCell ws i j then H Q i j else 0 := by
  induction ws with
  | nil => simp [within, takeCell]
  | cons w ws ih =>
    by_cases hi : i ∈ w <;> by_cases hj : j ∈ w <;>
      simp [within, takeCell, hi, hj, ih, inversions]

def front (ws : List (List ι)) (mark : ι → Bool) := ws.flatten.filter mark
def back (ws : List (List ι)) (mark : ι → Bool) := ws.flatten.filter fun i => !mark i

/-- Split in place, retaining the order inside each resulting piece. -/
def split (ws : List (List ι)) (mark : ι → Bool) :=
  ws.flatMap (fun w => [w.filter mark, w.filter (fun i => !mark i)])

omit [DecidableEq ι] in
theorem flatten_split (ws : List (List ι)) (mark : ι → Bool) :
    (split ws mark).flatten =
      ws.flatMap (fun w => w.filter mark ++ w.filter (fun i => !mark i)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [split, List.flatMap_cons, List.cons_append, List.nil_append,
      List.flatten_cons] at ih ⊢
    rw [ih, List.append_assoc]

variable (A : ι → Finset α) (P : Finset α) (ws : List (List ι)) (mark : ι → Bool)

omit [DecidableEq ι] in
theorem disjoint (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    Disjoint (cover A (front ws mark)) (cover A (back ws mark)) := by
  apply disjoint_cover
  intro i hi j hj
  refine ha i j ?_
  rintro rfl
  have h := (List.mem_filter.mp hi).2
  have h' := (List.mem_filter.mp hj).2
  simp [h] at h'

def volume (f : Finset α → ℝ) := mass f P (cover A (front ws mark)) (cover A (back ws mark))

def program := sample A P (front ws mark) (back ws mark)

omit [DecidableEq ι] in
theorem cost {d : ℕ} (hl : ws.flatten.length ≤ 2 ^ d) :
    costBound (8 * d + 4) (2 * d) (program A P ws mark) := by
  have h : depth (front ws mark) (back ws mark) ≤ 2 * d := by
    rw [depth, two_mul]
    exact Nat.add_le_add
      (Nat.clog_le_of_le_pow ((List.length_filter_le _ _).trans hl))
      (Nat.clog_le_of_le_pow ((List.length_filter_le _ _).trans hl))
  exact costBound_mono (sample_bound _ _ _ _) (by omega) h

variable (π : ι → I) (x : I)

def l : Option (ι × ι) → I
  | none => x
  | some (_, j) => π j
def r : Option (ι × ι) → I
  | none => x
  | some (i, _) => π i

def keep : Option (ι × ι) → ℝ
  | none => 0
  | some (i, j) => if takeCell ws i j then 1 else 0

variable (f : Ω → Finset α → ℝ) (sgn : ℝ) (rec : Ω → Option (ι × ι) → ℕ)

def multiplier (o : Ω) (z : Option (ι × ι)) := sgn * volume A P ws mark (f o) * keep ws z

variable [Fintype ι]

def draw : PairDraw Ω I :=
  PairDraw.make (fun o => law (f o) (program A P ws mark)) rec
    (fun _ => l π x) (fun _ => r π x) (multiplier A P ws mark f sgn)

theorem valid (ν : SlabSlack.Law Ω) : (draw A P ws mark π x f sgn rec).Valid ν :=
  PairDraw.valid_make _ _ _ _ _ (fun _ _ _ => law_nonneg _ _ _) (fun _ _ => law_sum _ _)

theorem bound (D : I → I → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hr : ∀ w ∈ ws, ∀ i ∈ w, ∀ j ∈ w, D (π j) (π i) ≤ R)
    (hs : |sgn| ≤ 1) (o : Ω) (hv : 0 ≤ volume A P ws mark (f o))
    (a : Fin (draw A P ws mark π x f sgn rec).n) :
    |(draw A P ws mark π x f sgn rec).coeff o a| *
      D ((draw A P ws mark π x f sgn rec).left o a)
        ((draw A P ws mark π x f sgn rec).right o a) ≤ R * volume A P ws mark (f o) := by
  suffices ht : ∀ z, |multiplier A P ws mark f sgn o z| * D (l π x z) (r π x z) ≤
      R * volume A P ws mark (f o) from ht ((Fintype.equivFin _).symm a)
  have hnn := mul_nonneg hR hv
  rintro (_ | ⟨i,j⟩)
  · simpa [multiplier, keep] using hnn
  · by_cases ht : takeCell ws i j
    · obtain ⟨w, hw, hi, hj⟩ := same_parent ht
      rw [multiplier, keep, ite_eq_left ht, mul_one, abs_mul, abs_of_nonneg hv, l, r]
      refine (mul_le_mul_of_nonneg_left (hr w hw i hi j hj) (mul_nonneg (abs_nonneg _) hv)).trans ?_
      rw [mul_comm R]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hv hs) hR
    · simpa [multiplier, keep, ht] using hnn

theorem zero (o : Ω) (hv : volume A P ws mark (f o) = 0)
    (a : Fin (draw A P ws mark π x f sgn rec).n) :
    (draw A P ws mark π x f sgn rec).coeff o a = 0 := by
  simp [draw, PairDraw.make, multiplier, hv]

variable [DecidableEq I]

def coordinate (f : Finset α → ℝ) (u : List ι) (i : I) :=
  scan A (price A f (fun j => if i = π j then 1 else 0)) P u

omit [Fintype ι] in
private theorem scaled (o : Ω) (i : I) (z : Option (ι × ι)) :
    signedPair (l π x z) (r π x z) (multiplier A P ws mark f sgn o z) i =
      sgn * (volume A P ws mark (f o) *
        signedPair (l π x z) (r π x z) (keep ws z) i) := by
  unfold signedPair multiplier
  split_ifs <;> ring

omit [Fintype ι] in
private theorem action (o : Ω) (i : I) (Q : Finset α) (a b : ι) :
    testedCell A (fun z => signedPair (l π x z) (r π x z) (keep ws z) i) (f o) Q a b =
      within (exchange A (price A (f o) (fun j => if i = π j then 1 else 0))) ws Q a b := by
  rw [testedCell, within_eq, exchange_price, keep, l, r]
  unfold signedPair
  split_ifs <;> ring

/-- The exact mean is the signed difference of the old and refined
greedy price, projected to the requested output label. -/
theorem mean_eq (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hl : ws.flatten.Nodup)
    (o : Ω) (hf : IsSubmodular (f o)) (i : I) :
    (draw A P ws mark π x f sgn rec).mean o i =
      sgn * (coordinate A P π (f o) ws.flatten i -
        coordinate A P π (f o) (split ws mark).flatten i) := by
  rw [draw, PairDraw.mean_make]
  simp only [scaled]
  have hr : ∀ (a : ℝ) (g : Option (ι × ι) → ℝ),
      (∑ z, law (f o) (program A P ws mark) z * (a * g z)) =
        a * ∑ z, law (f o) (program A P ws mark) z * g z := by
    intro a g
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hr, hr, law_mean, volume, program, sample_scaled _ _ hf _ (disjoint A ws mark ha)]
  rw [coordinate, coordinate, flatten_split, simultaneous_change _ _ _ _ hl]
  refine congrArg (sgn * ·) (grid_congr A P ?_)
  exact fun Q a _ b _ => action A ws π x f o i Q a b

end Pass
end
end SFM.PriceTransport
