module

public import SFM.RestrictionAuditSetupRepresentative
public import SFM.PriceTransportTrial

/-!
# The phase average belongs to a finite catalogue

A real phase distribution may vary continuously with the posterior.
Its rounded probabilities use at most twice the number of phases as
the integer weight of each phase. Reindexing the support by Fin m
therefore leaves only finitely many possible aggregate experiments.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Setup
open Finset MeasuredSample PriceTransport SlabSlack
open scoped Classical
noncomputable section

variable {α J : Type} [Fintype α] [DecidableEq α] (μ : SlabSlack.Law J)

omit [Fintype α] [DecidableEq α] in
theorem tokens_le {j : J} (hj : j ∈ μ.support) :
    Choice.tokens μ j ≤ 2 * μ.support.card := by
  have hh : μ.prob j ≤ 1 := (single_le_sum (f := μ.prob) μ.nonneg hj).trans_eq μ.mass
  have hh' := μ.nonneg j hj
  have hx : (Choice.tokens μ j : ℝ) ≤ 2 * (μ.support.card : ℝ) :=
    (Nat.floor_le (by positivity : 0 ≤ 2 * (μ.support.card : ℝ) * μ.prob j)).trans
      (mul_le_of_le_one_right (by positivity) hh)
  exact_mod_cast hx

def combined (U : Finset (Finset α)) (q b : ℕ) (δ : ℝ) (S : J → Finset (Stamp α)) :
    Goal α (Stamp α) :=
  fun f g => (Choice.rounded μ).mean fun j => sampler U q b δ (S j) f g

def pool (C : Finset (Stamp α)) (M q b : ℕ) (δ : ℝ) : Finset (Goal α (Stamp α)) :=
  (range (M+1)).biUnion fun m => univ.image fun z :
      Finset (Finset α) × (Fin m → Fin (2*M+1) × ↥C.powerset) =>
    let w := fun i => ((z.2 i).1.val : ℝ)
    fun f g => ∑ i, w i / (∑ t, w t) * sampler z.1 q b δ (z.2 i).2.val f g

private theorem support_sum (e : Fin μ.support.card ≃ ↥μ.support) (u : J → ℝ) :
    ∑ i, u (e i).val = ∑ j ∈ μ.support, u j :=
  (e.sum_comp (fun i => u i.val)).trans (sum_coe_sort μ.support u)

theorem combined_mem (U : Finset (Finset α)) (q b : ℕ) (δ : ℝ)
    {S : J → Finset (Stamp α)} {C : Finset (Stamp α)} {M : ℕ}
    (hs : ∀ j ∈ μ.support, S j ⊆ C) (hm : μ.support.card ≤ M) :
    combined μ U q b δ S ∈ pool C M q b δ := by
  let e : Fin μ.support.card ≃ ↥μ.support :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let z := fun i => ((⟨Choice.tokens μ (e i).val, Nat.lt_succ_of_le
    ((tokens_le μ (e i).property).trans (Nat.mul_le_mul_left 2 hm))⟩ : Fin (2*M+1)),
      (⟨S (e i).val,mem_powerset.mpr (hs _ (e i).property)⟩ : ↥C.powerset))
  refine mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hm),?_⟩
  refine mem_image.mpr ⟨(U,z),mem_univ _,?_⟩
  funext f g
  have hden := support_sum μ e (fun j => (Choice.tokens μ j : ℝ))
  dsimp only [z]
  rw [hden]
  exact support_sum μ e (fun j =>
    (Choice.rounded μ).prob j * sampler U q b δ (S j) f g)

end
end SFM.RestrictionAudit.Setup
