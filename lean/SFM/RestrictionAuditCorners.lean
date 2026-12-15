module

public import SFM.RestrictionAuditThresholds
public import SFM.RelativeGainCellCompile
public import SFM.RepairProfile

/-!
# Reading a window from purchased physical masks

The four expanded addresses used for measuring a mixed gap contain
the corner addresses needed to choose a window for a pressure test.
This remains true if the physical masks were paid at an earlier time.
-/

@[expose] public section
namespace SFM.RestrictionAudit

open Finset Interleave LiveProgress.Frame.Windows.ProbeLayout
open scoped Classical
noncomputable section

variable {α γ : Type} [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
  (ρ : Labels γ α) (paid : List (Finset γ)) {P U V : Finset α}

theorem physical_corners
    (hp : HasCorners paid (expand ρ P) (active ρ U) (active ρ V)) :
    HasCorners (available ρ paid) P U V := by
  simpa only [HasCorners, mem_available, union_active] using hp

theorem corners_of_four (hd : Disjoint U V)
    (hp : Repair.four (expand ρ) (P ∪ U) (P ∪ V) ⊆ paid.toFinset) :
    HasCorners (available ρ paid) P U V := by
  have hi : (P ∪ U) ∩ (P ∪ V) = P := by
    rw [← union_inter_distrib_left, disjoint_iff_inter_eq_empty.mp hd, union_empty]
  have hu : (P ∪ U) ∪ (P ∪ V) = P ∪ U ∪ V := by
    ext i
    simp only [mem_union]
    tauto
  rw [Repair.four, hi, hu] at hp
  simp only [HasCorners, mem_available]
  exact ⟨List.mem_toFinset.mp (hp (by simp)), List.mem_toFinset.mp (hp (by simp)),
    List.mem_toFinset.mp (hp (by simp)), List.mem_toFinset.mp (hp (by simp))⟩

theorem corners_of_masks {Q R : Finset α} (hd : Disjoint U V)
    (hQ : expand ρ Q = expand ρ (P ∪ U)) (hR : expand ρ R = expand ρ (P ∪ V))
    (hp : Repair.four (expand ρ) Q R ⊆ paid.toFinset) :
    HasCorners (available ρ paid) P U V := by
  apply corners_of_four ρ paid hd
  simpa only [Repair.four, expand_inter, expand_union, ← hQ, ← hR] using hp

end
end SFM.RestrictionAudit
