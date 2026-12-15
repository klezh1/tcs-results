module

public import SFM.SlabLocalRead

/-!
# Paid birth records at the physical addresses

A tape fixes the masks before the batch is run. The widths are decoded
from the final reply, so a controller need store only those affine forms.
Endpoints and the two original extreme sets are present even on a row
where the virtual calibration check fails.
-/

@[expose] public section
namespace SFM.SlabLocal
open Finset Slab Kernels Competitor FiniteMenu
open scoped Classical
noncomputable section

variable {n : ℕ} {α ι σ : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι]
  (ρ : RestrictionAudit.Labels (Fin n) α) (D : Layout α ι σ)
  (T : σ → List (Finset α))

def required := insert (∅ : Finset (Fin n)) (insert univ
  (univ.biUnion fun z => sampleAddresses ρ D z (T z)))

theorem required_size (s : Budget.Scale) (ht : ∀ z, (T z).length = trials s) :
    (required ρ D T).card ≤ Fintype.card σ * (2 * (trials s + 1)) + 2 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)) 1)
  refine card_biUnion_le.trans ((sum_le_sum
    (fun z _ => (sample_count ρ D z (T z)).trans_eq (by rw [ht]))).trans ?_)
  rw [sum_const,card_univ,smul_eq_mul]

structure Paid (h : List (Finset (Fin n))) : Prop where
  empty : (∅ : Finset (Fin n)) ∈ h
  full : (univ : Finset (Fin n)) ∈ h
  sample : ∀ z, ∀ U ∈ sampleAddresses ρ D z (T z), U ∈ h

namespace Paid
variable {ρ D T} {h k : List (Finset (Fin n))}

theorem of_required (hpaid : ∀ U ∈ required ρ D T, U ∈ h) : Paid ρ D T h :=
  ⟨hpaid _ (mem_insert_self _ _), hpaid _ (mem_insert_of_mem (mem_insert_self _ _)),
    fun z _ hu => hpaid _ (mem_insert_of_mem (mem_insert_of_mem
      (mem_biUnion.mpr ⟨z,mem_univ _,hu⟩)))⟩

omit [Fintype σ] in
theorem longer (p : Paid ρ D T h) (hl : h ⊆ k) : Paid ρ D T k :=
  ⟨hl p.empty,hl p.full,fun z U hu => hl (p.sample z U hu)⟩

omit [Fintype σ] in
theorem boundaries (p : Paid ρ D T h) (z : σ) :
    RestrictionAudit.expand ρ (D.start z) ∈ h ∧
    RestrictionAudit.expand ρ (D.start z ∪ D.region z) ∈ h :=
  ⟨p.sample z _ (endpoints ρ D z (T z)).1,p.sample z _ (endpoints ρ D z (T z)).2⟩

end Paid

variable (M : Global n) (hn : 2 ≤ n) (v : Menu.Signs M.I)

def widths (z : σ) :=
  measure ρ D z (best ρ D z M hn (T z) v)

omit [Fintype σ] in
theorem widths_in (z : σ) : widths ρ D T M hn v z ∈ M.measured :=
  measure_stock ρ D z M hn _

omit [Fintype σ] in
theorem widths_paid {h : List (Finset (Fin n))} (hp : Paid ρ D T h) (z : σ) :
    (widths ρ D T M hn v z).Supported h :=
  paid_measure ρ D z (hp.sample z) _ (best_mem ρ D z M hn _ _)

omit [Fintype σ] in
theorem widths_valid (f : Finset (Fin n) → ℝ) {h : List (Finset (Fin n))}
    (hp : Paid ρ D T h) (hv : v = observe M.target f h)
    (hg : ∀ z, Reaches ρ D z (T z) f) :
    Valid ρ D f (fun z => (widths ρ D T M hn v z).eval f) := by
  constructor
  · intro z
    obtain ⟨Y,hy,hy'⟩ := hg z
    have hw := best_spec ρ D z M hn (T z) v f (hp.sample z) hv Y
      (mem_insert_of_mem (List.mem_toFinset.mpr hy))
    rw [widths,eval_measure]
    exact mask_upper ρ D z f _ fun X => (hy' X).trans (mul_le_mul_of_nonneg_left hw
      (by norm_num))
  · intro z
    let Y := best ρ D z M hn (T z) v
    exact ⟨_,_,sides D z Y,by rw [widths,eval_measure,mask_width]⟩

end
end SFM.SlabLocal
