module

public import JRP.OracleDefs

/-!
For an integer submodular capacity f, the natural matroid rank on its
unit elements is the minimum of f(X)+|S∖X| over X⊆S. Only rank axioms
are required, so no general matroid package is needed.
-/

@[expose] public section
namespace JRP.Oracle
open Finset
open scoped Classical
noncomputable section

def rankFee (f : Fee) (S : Finset Job) : ℕ :=
  S.powerset.inf' (powerset_nonempty S) fun X => f X + (S \ X).card

def rankAxioms (g : Fee) : Prop :=
  good g ∧ ∀ S, g S ≤ S.card

end
end JRP.Oracle
