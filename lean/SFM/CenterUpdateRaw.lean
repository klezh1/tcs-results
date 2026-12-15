module

public import SFM.CenterUpdateCommon

/-!
# Equality of raw field tables between resets

The existential choice of the installed bank sees only the comparison
metric, the old reference, the fixed mesh, and the marks. This
extensionality argument removes the retained proofs before comparing
the two choices.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch
open Finset Budget LiveProgress LiveProgress.Reset BaseField RestrictionAudit
open scoped Classical
noncomputable section

variable {s : Scale} {m : ℕ}

private def permitted (s : Scale) (Z : Finset (Index m)) (v : Reset.Projection.Reference m (mesh s))
    (μ : Index m → Index m → ℝ) (S : Bank μ (s.p 64) (Repair.Dyadic.unit (mesh s)) (mesh s)) :=
  (∀ j : Fin (mesh s + 1), 4 * s.p (-15872000) < BaseField.span (Repair.Dyadic.unit (mesh s)) j.val →
    ∀ z i, (S j).raw z i = 0) ∧
  (∀ j z i, s.p 2240064 ≤ Fintype.card (Index m) → i ∉ Z → (S j).raw z i = v j z i)

private theorem same_raw {μ ν : Index m → Index m → ℝ}
    (Z : Finset (Index m)) (v : Reset.Projection.Reference m (mesh s))
    (h : ∃ S, permitted s Z v μ S) (h' : ∃ S, permitted s Z v ν S) (he : μ = ν) :
    ∀ j z i, (h.choose j).raw z i = (h'.choose j).raw z i := by
  subst ν
  intro j z i
  rfl

variable {L Ω : Type} [Fintype L] [Fintype Ω] {n : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T T' : E.Row} {Z Z' : Finset (Index m)}

def Row.primary (R : E.Row) :=
  offset s (fun i => E.coefficients.a (R.visit.rep E.order i)) R.visit.raw

namespace Watch
variable (W : E.Watch R T Z) (A : E.Palette)
    (hz : (Z.card : ℝ) ≤ s.p 2240000) (hr : ∀ i ∉ Z, R.visit.rep E.order i = i)
    (Y : E.Watch R T' Z') (hz' : (Z'.card : ℝ) ≤ s.p 2240000)
    (hr' : ∀ i ∉ Z', R.visit.rep E.order i = i)

theorem primary_eq : W.current.G.base = R.primary := rfl

theorem bank_eq (h : Z = Z') :
    ∀ j z i, ((W.installed A hz hr).bank j).raw z i = ((Y.installed A hz' hr').bank j).raw z i := by
  subst Z'
  exact same_raw (μ := W.current.G.base) (ν := Y.current.G.base) Z A.reference
    (A.allowed R T Z W hz hr) (A.allowed R T' Z Y hz' hr') (W.primary_eq.trans Y.primary_eq.symm)

end Watch
end
end SFM.CenterUpdate.Host.Epoch
