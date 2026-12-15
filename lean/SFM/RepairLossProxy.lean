module

public import SFM.RepairLossTie

/-!
# Reading only the gain after ties have been refined

Run the merge inequality on the join of each tie with its successors.
The gain between the two refined scans pays the whole original loss.
Its upper bound is at most twice the residual at the original order.
No individual order inside an equal-key group needs to be measured.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport Slots Runs
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {R : Scene α ι B Z} {P : Finset α} {l : List ι} {f : Finset α → ℝ}

def proxy (R : Scene α ι B Z) (f : Finset α → ℝ) (P : Finset α) (l : List ι) :=
  2 * (priceScan R.atom R.label f P R.Y (R.sorted l) -
       priceScan R.atom R.label f P R.Y (R.localSort (R.clumps l)))

variable [Nonempty Z]

theorem localSort_merge {r : List (List ι)}
    (hs : R.Segment P r.flatten) (ho : R.Ordered r.flatten) (hf : IsSubmodular f) :
    R.Drop f P (R.localSort r) (R.sorted r.flatten) := by
  induction r generalizing P with
  | nil =>
    have he : R.sorted [] = [] := (List.Perm.nil_eq (R.sorted_perm [])).symm
    simp [localSort,he,Drop]
  | cons u r ih =>
    rw [List.flatten_cons] at hs ho ⊢
    obtain ⟨_,_,_,_,hm⟩ := merge hs ho.split.2.2
    have hleft : R.Drop f P (R.sorted u) (R.sorted u) := by simp [Drop]
    have hright := ih hs.split.2.1 ho.split.2.1
    rw [Path.cover_perm R.atom (R.sorted_perm u)] at hright
    have hp := (R.localSort_perm r).symm.trans (R.sorted_perm r.flatten)
    exact (hleft.append hright (List.Perm.refl _) hp).join (hm f hf).2.1

theorem proxy_bounds (hs : R.Segment P l) (ho : R.Ordered l) (hf : IsSubmodular f) :
    R.loss f P l ≤ R.proxy f P l ∧ R.proxy f P l ≤ 2 * R.residual f P l := by
  obtain ⟨he,_,hc⟩ := clumps_spec ho
  have hseg : R.Segment P (R.clumps l).flatten := he.symm ▸ hs
  have hor : R.Ordered (R.clumps l).flatten := he.symm ▸ ho
  have hp := R.localSort_perm (R.clumps l)
  have hd := localSort_drop hc hseg hf
  have hm := localSort_merge hseg hor hf
  have ht := hor.equal (localSort_ordered hc hor) hp (f := f) (P := P)
  rw [he] at hp hd hm ht
  have hg : R.proxy f P l =
      2 * (R.residual f P (R.localSort (R.clumps l)) - R.residual f P (R.sorted l)) := by
    unfold proxy residual
    rw [scanWeighted_change _ _ _ _ (fun _ => (hp.symm.trans (R.sorted_perm l)).mem_iff)]
    rfl
  rw [hg]
  constructor
  · rw [loss,← ht]
    exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans hm)
  · exact mul_le_mul_of_nonneg_left ((sub_le_self _
      ((hs.perm (R.sorted_perm l)).residual_nn hf)).trans hd.decreases) zero_le_two

end
end SFM.BaseField.Scene
