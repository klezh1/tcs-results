module

public import SFM.SlabLocalAtomAddress
public import SFM.LiveProgressModel

/-!
# Equality of the two measured transport tables
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g')
    (hZ : Z = Z') (hp : W.position = Y.position)

variable {k k' : E.SlotIndex} (D : Design W.current k n (mesh s))
    (D' : Design Y.current k' n (mesh s)) (ρ : Labels (Fin n) (Fin m))

theorem model_images_atomEquiv (U : Finset J.active.Index) :
    (J.model D ρ).images U =
      (J'.model D' ρ).images (U.map (atomEquiv J J' hZ hp).toEmbedding) := by
  rw [J.model_images,J'.model_images,map_eq_image]
  exact expand_physical J J' hZ hp ρ U

theorem model_table_atomEquiv (f : Finset (Fin n) → ℝ) (U : Finset J.active.Index) :
    (J.model D ρ).table f U =
      (J'.model D' ρ).table f (U.map (atomEquiv J J' hZ hp).toEmbedding) := by
  rw [J.model_table,J'.model_table,map_eq_image]
  exact table_atomEquiv J J' hZ hp ρ f U

end
end SFM.LiveProgress.Reset.Projection
