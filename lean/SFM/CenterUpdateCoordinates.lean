module

public import SFM.CenterUpdateCollapse
public import SFM.CenterUpdateThresholds

/-!
# Identification of the angular and physical centers

The price calculations on individual labels and whole atoms use
the same physical mesh values as the level-set measurements.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Projection
open Finset Budget RestrictionAudit Repair.Dyadic Repair.Phases
open scoped Classical
noncomputable section

variable {L Ω γ : Type} [Fintype L] [Fintype Ω] [Fintype γ] [DecidableEq γ] {s : Budget.Scale}
    {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m} (J : Projection W g)

theorem angular : J.active.angular = Scores.center (unit (mesh s))
    (fun i => W.position (g.rep (J.active.leader i))) :=
  funext fun _ => (W.physical _).symm

theorem label_center : (fun i => W.current.q (J.active.vertex i)) =
    Scores.center (unit (mesh s)) (W.position ∘ g.rep) :=
  funext fun _ => (W.physical _).symm

theorem atom_center : J.active.layout.q ∘ J.active.atom =
    Scores.center (unit (mesh s)) (W.position ∘ g.rep) :=
  funext fun i => ((J.active.member_angle (J.active.mem_atom.mpr rfl :
    i ∈ J.active.members (J.active.atom i))).symm.trans (W.physical _).symm)

theorem member_tick {x : Fin g.size} {i : J.active.Index} (h : x ∈ J.active.members i) :
    W.position (g.rep x) = W.position (g.rep (J.active.leader i)) :=
  (Folds.tick_increasing 0 (unit_pos (mesh s))).injective (J.active.member_angle h)

theorem submodular (ρ : Labels γ (Fin m)) (f : Finset γ → ℝ) (hf : IsSubmodular f) :
    IsSubmodular (f ∘ expand ρ) := by
  rw [← physical_expansion ρ]
  exact Repair.expand_submodular (apart ρ) f hf

end
end SFM.CenterUpdate.Host.Epoch.Projection
