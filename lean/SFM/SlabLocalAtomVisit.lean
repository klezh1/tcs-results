module

public import SFM.SlabLocalAtomModel
public import SFM.LiveProgressSite
public import SFM.SparseLive

/-!
# The measured model and the retained site charge the same whole atoms
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Projection
open Finset Slab SlabSlack Kernels FiniteMenu RestrictionAudit LiveProgress LiveProgress.Reset
open scoped Classical
noncomputable section

variable {L Ω β : Type} [Fintype L] [Fintype Ω] [LinearOrder β] {s : Budget.Scale}
    {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m} (J : Projection W g)
    {k : E.SlotIndex} (D : Design W.current k n (mesh s)) (ρ : Labels (Fin n) (Fin m))
    {ν : Law Ω} {f : Ω → Finset (Fin n) → ℝ} {K : Finset (Form (Finset (Fin n)))}
    {l : List (Finset (Fin n))}
    (H : Site ν f K l (compose ρ g.labels) J.active.layout)
    (r : Fin g.size ↪ β)

theorem model_table_visit (o : Ω) (ho : o ∈ ν.support) :
    (J.model D ρ).table (f o) = Competitor.table J.active.layout.A (H.visit r o).f := by
  rw [H.visit_at r o ho]
  exact funext (J.model_table D ρ (f o))

theorem model_table_sparse {t : Scale J.active.Index} (V : H.Measurements r t)
    (o : Ω) (ho : o ∈ ν.support) :
    (J.model D ρ).table (f o) = Sparse.oracle V.frame o :=
  J.model_table_visit D ρ H r o ho

end
end SFM.CenterUpdate.Host.Epoch.Projection
