module

public import SFM.RelativeGainSortTrace
public import SFM.InternalPricePatchPrice

/-!
# The local invoice for a newly occupied row

An exceptional label or a discontinuity of a prefix accounts for one
path in the comparison tree. The terms at the root are paid in full.
-/

@[expose] public section
namespace SFM.Sparse.Canon
open Finset BaseField BaseField.Slots Repair InternalPrice RelativeGain.Trace
open InformationCost FiniteMenu
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {Y Z : Type} [Fintype Y] [Fintype Z]
    {n N l : ℕ} {a b u h C : ℝ} (K : Canon s Y Z n N l a b u h C)
    {K' : Canon s Y Z n N l a b u h C} (A : Finset (Fin l)) (c : Finset (Fin l → Prop))
    [Nonempty Z] [Nonempty Y]

theorem local_cover (hq : K.q = K'.q)
    (hc : ∀ p ∈ c, ∀ i j, K.q j ≤ K.q i → p j → p i)
    (he : ∀ L : List (Fin l), (∃ x y, List.finRange l = x ++ L ++ y) →
      (∀ i ∈ L, i ∉ A) →
      (∀ p ∈ c, ∀ i ∈ L, ∀ j ∈ L, p i ↔ p j) → K.Exterior K' L) :
    K.design.acts ⊆ K.patch (A ∪ markers c) ++ K'.design.acts := by
  apply K.patch_cover _ hq
  intro L hL hz
  have ha : ∀ i ∈ L, i ∉ A :=
    fun i hi h => hz i hi (mem_union_left _ h)
  have hm : ∀ i ∈ L, i ∉ markers c :=
    fun i hi h => hz i hi (mem_union_right _ h)
  exact he _ hL ha (constant_on K.order hc hL hm)

variable {α ι : Type} [DecidableEq α]

theorem local_price (hz : mult Y ≤ (InformationCost.pool n:ℝ))
    (hu : h/u ≤ (overhead n:ℝ)^32) (L : Port (Fin l) α ι) :
    (Schedule.cost ((K.patch (A ∪ markers c)).map (fun I => (L.push I).anchor)) n : ℝ) ≤
      (overhead n:ℝ)^3146 * ((A.card:ℝ) + c.card + 1) := by
  refine (K.physical_price _ hz hu L).trans ?_
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg _) _)
  apply add_le_add_left
  exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left (RelativeGain.Trace.small c) _)

end
end SFM.Sparse.Canon
