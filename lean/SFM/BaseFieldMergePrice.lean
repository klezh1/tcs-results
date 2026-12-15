module

public import SFM.BaseFieldSwap
public import SFM.PriceTransportQuotient
import Mathlib.Tactic.Positivity

/-!
# A weighted potential at the actual prefixes

A scan projected through any label map gives a base of its tile
quotient. Labels need not be unique. The weighted residual at these
prices decreases by the exact gain under a serial merge, and controls
the local mask energy of each consecutive pair at its true prefix.
-/

@[expose] public section
noncomputable section
namespace SFM.BaseField.Slots
open Finset Interleave PriceTransport PriceTransport.Pass Widths

variable {α ι X : Type*} [DecidableEq α] [DecidableEq X]
    (A : ι → Finset α) (r : ι → X) {f : Finset α → ℝ}

theorem scan_sum (f : Finset α → ℝ) (P : Finset α) (l : List ι) (S : Finset X) :
    ∑ i ∈ S, coordinate A P r f l i =
      priceScan A r f P (fun i ↦ if i ∈ S then 1 else 0) l := by
  induction l generalizing P with
  | nil => simp [coordinate, priceScan, scan]
  | cons i l ih =>
    simp only [coordinate, priceScan, scan, sum_add_distrib] at ih ⊢
    rw [ih]
    simp only [price, mul_ite, mul_one, mul_zero, sum_ite_eq', Function.comp_apply]

theorem scan_dot [Fintype X] (f : Finset α → ℝ) (P : Finset α) (l : List ι) (v : X → ℝ) :
    ∑ i, v i * coordinate A P r f l i = priceScan A r f P v l := by
  induction l generalizing P with
  | nil => simp [coordinate, priceScan, scan]
  | cons i l ih =>
    simp only [coordinate, priceScan, scan, mul_add, sum_add_distrib] at ih ⊢
    rw [ih]
    simp only [price, mul_ite, mul_one, mul_zero, sum_ite_eq', Function.comp_apply,
      mem_univ, ite_true]
    rw [mul_comm]

/-- Local slack of a mask in the projected scan. -/
def scanResidual (f : Finset α → ℝ) (P : Finset α) (l : List ι) (S : Finset X) :=
  Widths.residual (quotient A P l r f) (coordinate A P r f l) S

theorem residual_append (hf : IsSubmodular f) (P : Finset α) {l m : List ι}
    (hd : Disjoint (cover A l) (cover A m)) (S : Finset X) :
    scanResidual A r f P l S + scanResidual A r f (P ∪ cover A l) m S ≤
      scanResidual A r f P (l ++ m) S := by
  have hsubset (w : List ι) : expand A w r S ⊆ cover A w := by
    intro x hx
    obtain ⟨i,hi,_,hx⟩ := (expand_mem A w r).mp hx
    exact atom_subset_cover A hi hx
  have he : expand A (l ++ m) r S = expand A l r S ∪ expand A m r S := by
    simp only [expand,List.filter_append,cover_append]
  have h := mass_nonneg hf (P ∪ expand A l r S) (hd.mono_right (hsubset m))
  rw [mass,union_assoc P _ (cover A l),union_eq_right.mpr (hsubset l)] at h
  simp only [scanResidual,Widths.residual,scan_sum,priceScan,scan_append,quotient,he,
    ← union_assoc]
  linarith only [h]

theorem scanResidual_nonneg (hf : IsSubmodular f) (P : Finset α) {l : List ι}
    (hd : l.Pairwise fun i j ↦ Disjoint (A i) (A j)) (S : Finset X) :
    0 ≤ scanResidual A r f P l S := by
  induction l generalizing P with
  | nil => simp [scanResidual,Widths.residual,coordinate,scan,quotient,expand,cover]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.pairwise_cons.mp hd
    have hd' : Disjoint (cover A [i]) (cover A l) := by
      refine disjoint_cover A ?_
      intro j hj
      rw [List.mem_singleton.mp hj]
      exact hi
    have h := residual_append A r hf P hd' S
    have hzero : scanResidual A r f P [i] S = 0 := by
      rw [scanResidual,Widths.residual,scan_sum]
      by_cases hs : r i ∈ S <;>
        simp [priceScan,scan,price,quotient,expand,cover,hs]
    rw [hzero, zero_add, List.singleton_append] at h
    exact (ih _ hl).trans h

theorem scan_base [Fintype X] (hf : IsSubmodular f) (P : Finset α) {l : List ι}
    (hd : l.Pairwise fun i j ↦ Disjoint (A i) (A j)) :
    IsBase (quotient A P l r f) (coordinate A P r f l) := by
  constructor
  · intro S
    exact sub_nonneg.mp (scanResidual_nonneg A r hf P hd S)
  · rw [scan_sum,quotient,expand_univ,priceScan]
    exact scan_price_one A f P (fun _ _ ↦ by simp)

theorem scanResidual_eq {Y : Type*} [DecidableEq Y] (s : ι → Y)
    (f : Finset α → ℝ) (P : Finset α) (l : List ι) {S : Finset X} {T : Finset Y}
    (he : ∀ i ∈ l, r i ∈ S ↔ s i ∈ T) :
    scanResidual A r f P l S = scanResidual A s f P l T := by
  have hu : expand A l r S = expand A l s T := by
    unfold expand
    exact congrArg (cover A) (List.filter_congr fun i hi ↦ by simp [he i hi])
  simp only [scanResidual,Widths.residual,scan_sum,quotient,hu,priceScan]
  congr 1
  exact scan_congr A P fun Q i hi ↦ by simp [price,he i hi]

section Weighted

variable {B Z : Type} [Fintype B] [DecidableEq B] [Fintype Z]
    {N : ℕ} {a b u h : ℝ} {q : B → ℝ} {z : Z → B → ℝ} {F G : Finset B}
    (s : ι → B)

def scanWeighted (f : Finset α → ℝ) (P : Finset α)
    (N : ℕ) (b u h : ℝ) (q : B → ℝ) (z : Z → B → ℝ) (F G : Finset B) (l : List ι) :=
  weighted N b u h q z F G (quotient A P l s f) (coordinate A P s f l)

theorem scanWeighted_nonneg (hf : IsSubmodular f) (P : Finset α) {l : List ι}
    (hd : l.Pairwise fun i j ↦ Disjoint (A i) (A j)) (hu : 0 ≤ u) (hh : 0 ≤ h) :
    0 ≤ scanWeighted A s f P N b u h q z F G l :=
  weighted_nonneg hu hh (scan_base A s hf P hd)

theorem scanWeighted_change (f : Finset α → ℝ) (P : Finset α) {l m : List ι}
    (hs : ∀ i, i ∈ l ↔ i ∈ m) (N : ℕ) (b u h : ℝ) (q : B → ℝ) (z : Z → B → ℝ)
    (F G : Finset B) :
    scanWeighted A s f P N b u h q z F G l - scanWeighted A s f P N b u h q z F G m =
      priceScan A s f P (priority N b u h q z F G) m -
        priceScan A s f P (priority N b u h q z F G) l := by
  have he : quotient A P l s f = quotient A P m s f := by
    ext S
    rw [quotient,quotient]
    have he' : expand A l s S = expand A m s S := by
      ext x
      simp only [expand_mem,hs]
    rw [he']
  simp only [scanWeighted,weighted_eq,he,scan_dot]
  ring

/-- The two child potentials at their actual prefixes add to at most
the parent potential. -/
theorem scanWeighted_append (hf : IsSubmodular f) (P : Finset α) {l m : List ι}
    (hd : Disjoint (cover A l) (cover A m)) (hu : 0 ≤ u) (hh : 0 ≤ h) :
    scanWeighted A s f P N b u h q z F G l +
      scanWeighted A s f (P ∪ cover A l) N b u h q z F G m ≤
      scanWeighted A s f P N b u h q z F G (l ++ m) := by
  have hp (S : Finset B) := residual_append A s hf P hd S
  have ht := sum_le_sum (s := univ) (fun w _ ↦ hp (masks N b u q z w))
  rw [sum_add_distrib] at ht
  have hm : 0 ≤ mult Z := Nat.cast_nonneg _
  have hk := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (hp F) zero_le_two) (hp G))
    (show 0 ≤ 8 * mult Z * h by positivity)
  have ht' := mul_le_mul_of_nonneg_left ht hu
  simp only [scanWeighted,weighted,pairEnergy,CountSort.energy,scanResidual] at ht' hk ⊢
  linarith only [hk,ht']

theorem scanWeighted_slice (hf : IsSubmodular f) (P : Finset α) {l m n : List ι}
    (hd : (l ++ m ++ n).Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hu : 0 ≤ u) (hh : 0 ≤ h) :
    scanWeighted A s f (P ∪ cover A l) N b u h q z F G m ≤
      scanWeighted A s f P N b u h q z F G (l ++ m ++ n) := by
  obtain ⟨hlm,hn,hdn⟩ := List.pairwise_append.mp hd
  obtain ⟨hl,_,hdm⟩ := List.pairwise_append.mp hlm
  exact (le_add_of_nonneg_left (scanWeighted_nonneg A s hf P hl hu hh)).trans
    ((scanWeighted_append A s hf P (disjoint_cover A hdm) hu hh).trans
      ((le_add_of_nonneg_right (scanWeighted_nonneg A s hf _ hn hu hh)).trans
        (scanWeighted_append A s hf P (disjoint_cover A hdn) hu hh)))

/-- A tile quotient with the same fine masks on these atoms can be
used directly in the transport comparison. -/
theorem scanWeighted_energy [Fintype X] (hf : IsSubmodular f) (P : Finset α) {l : List ι}
    (hd : l.Pairwise fun i j ↦ Disjoint (A i) (A j)) (hh : 0 ≤ h)
    (M : ((Z × Bool) × Fin N) → Finset X)
    (he : ∀ w, ∀ i ∈ l, r i ∈ M w ↔ s i ∈ masks N b u q z w) :
    u * CountSort.energy M (quotient A P l r f) (coordinate A P r f l) ≤
      scanWeighted A s f P N b u h q z F G l := by
  have hm : 0 ≤ mult Z := Nat.cast_nonneg _
  have hmask : CountSort.energy M (quotient A P l r f) (coordinate A P r f l) =
      CountSort.energy (masks N b u q z) (quotient A P l s f) (coordinate A P s f l) :=
    sum_congr rfl fun w _ ↦ scanResidual_eq A r s f P l (he w)
  rw [hmask,scanWeighted,weighted]
  exact le_add_of_nonneg_left (mul_nonneg (by positivity) (add_nonneg
    (mul_nonneg zero_le_two (scanResidual_nonneg A s hf P hd F))
    (scanResidual_nonneg A s hf P hd G)))

namespace Tracks
variable [Nonempty Z] (t : Tracks N a b u q z)
  (hh : u ≤ h) (hq : ∀ i j, q i - q j ≤ 2*h)
include t hh hq

/-- Every strict merge pays for its original-score loss and its
count-dependent transport term out of the same decrease. -/
theorem merge_charge (hf : IsSubmodular f) (P : Finset α)
    (pre post : List ι) {L R : List ι} (hd : Disjoint (cover A L) (cover A R))
    {i j : B} (hl : ∀ x ∈ L, sameKey N b u q z F G (s x) i)
    (hr : ∀ y ∈ R, sameKey N b u q z F G (s y) j)
    (ho : ∀ x ∈ L, ∀ y ∈ R, q (s y) ≤ q (s x))
    (hi : invertedPair N b u q z F G i j) :
    let c := mass f (P ∪ cover A pre) (cover A L) (cover A R)
    let W := scanWeighted A s f P N b u h q z F G
    let old := pre ++ (L ++ R) ++ post
    let new := pre ++ (R ++ L) ++ post
    W new ≤ W old ∧
    c * step F G h u i j ≤ W old - W new ∧
    u * (|(tally N b u q z i:ℝ) - tally N b u q z j| + 2) * c ≤
      8 * mult Z * (W old - W new) ∧
    |priceScan A s f P q new - priceScan A s f P q old| ≤ 2 * (W old - W new) := by
  have hv := t.swap_gain A hh hq hf P s pre post hd hl hr ho hi
  have hm (x : ι) : x ∈ pre ++ (L ++ R) ++ post ↔ x ∈ pre ++ (R ++ L) ++ post := by
    simp only [List.mem_append]
    tauto
  dsimp only at hv ⊢
  rw [← scanWeighted_change A s f P hm N b u h q z F G] at hv
  exact ⟨sub_nonneg.mp hv.2.1,hv.2.2⟩

end Tracks
end Weighted
end SFM.BaseField.Slots
end

