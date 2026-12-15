module

public import SFM.CenterUpdateReindex
public import SFM.CenterUpdateTravel
public import SFM.LiveProgressRebase

/-!
# The old public price model evaluates every current ordinary row
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open scoped Classical
noncomputable section

open Slab SlabSlack Kernels FiniteMenu

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g')
    (hZ : Z = Z') (hp : W.position = Y.position) (hg : g = g')

local notation "e₀" => atomEquiv J J' hZ hp

variable (D : Design W.current E.slot n (mesh s))
    (D' : Design Y.current E.slot n (mesh s))
    (hb : ∀ j z i, (D.bank j).raw z i = (D'.bank j).raw z i) (ha : D.aux = D'.aux)
    (ρ : Labels (Fin n) (Fin m))
    {ν : Law Ω} {f : Ω → Finset (Fin n) → ℝ} {K : Finset (Form (Finset (Fin n)))}
    {l : List (Finset (Fin n))}
    (H : Site ν f K l (compose ρ g'.labels) J'.active.layout)
    {β : Type} [LinearOrder β] (r : Fin g'.size ↪ β)

include hg hb ha in
theorem evaluates (o : Ω) (ho : o ∈ ν.support) :
    Evaluates (J.model D ρ) (boosted J.active E.slot (s.p (-14912000)))
      (Design.scale J'.active E.slot) e₀ (D'.both J'.active) (f o) (H.visit r o) where
  cost := cost_identity J J' hZ hp hg D ρ
  center i := (congrFun (J.model_center D ρ) i).trans (angular_identity J J' hZ hp i)
  fields := field_identity J J' hZ hp hg D D' hb ha
  price i := (reference_identity J J' hZ hp hg D D' ρ (f o) i).trans
    (congrFun (J'.model_reference D' ρ H r o ho) (e₀ i))
  table U := (model_table_atomEquiv J J' hZ hp D D' ρ (f o) U).trans
    (congrFun (J'.model_table_visit D' ρ H r o ho) (U.map (e₀).toEmbedding))

end
end SFM.LiveProgress.Reset.Projection
