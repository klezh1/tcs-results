module

public import SFM.CenterUpdateIdentity
public import SFM.LiveProgressChoice

/-!
# The one-support cost remains unchanged throughout quiet updates
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open scoped Classical
noncomputable section

open PriceTransport

theorem travel_by_section {A B : Type} (e : A ≃ B) (d : A → A → ℝ) (d' : B → B → ℝ)
    (r : A → ℝ) (r' : B → ℝ) (hd : ∀ i j, d i j = d' (e i) (e j))
    (hr : ∀ i, r i = r' (e i)) (i j : Option A) :
    Travel.cost d r i j = Travel.cost d' r' (i.map e) (j.map e) := by
  cases i <;> cases j <;> simp only [Option.map_none,Option.map_some,Travel.cost,hd,hr]

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g')
    (hZ : Z = Z') (hp : W.position = Y.position) (hg : g = g')

local notation "e₀" => atomEquiv J J' hZ hp

include hg in
theorem boosted_identity (γ : ℝ) (i j : J.active.Index) :
    boosted J.active E.slot γ i j = boosted J'.active E.slot γ (e₀ i) (e₀ j) := by
  have hx : Boost.M W.current.G E.slot = Boost.M Y.current.G E.slot := by
    subst Z'
    exact W.contracted.symm.trans Y.contracted
  have hb : W.current.G.base = Y.current.G.base := W.primary_eq.trans Y.primary_eq.symm
  change max (W.current.G.base (J.active.mark i) (J.active.mark j) +
      |J.active.angular i - J.active.angular j| / 16)
      (γ * Boost.M W.current.G E.slot (J.active.mark i) (J.active.mark j)) =
    max (Y.current.G.base (J'.active.mark (e₀ i)) (J'.active.mark (e₀ j)) +
      |J'.active.angular (e₀ i) - J'.active.angular (e₀ j)| / 16)
      (γ * Boost.M Y.current.G E.slot (J'.active.mark (e₀ i)) (J'.active.mark (e₀ j)))
  rw [hb,hx,mark_identity J J' hZ hp hg,mark_identity J J' hZ hp hg,
    angular_identity J J' hZ hp,angular_identity J J' hZ hp]

variable (D : Design W.current E.slot n (mesh s)) (ρ : Labels (Fin n) (Fin m))

theorem model_radii (i : J.active.Index) :
    (J.model D ρ).radii i = radius (J.active.angular i) :=
  congrArg radius (congrFun (J.model_center D ρ) i)

include hg in
theorem cost_identity (i j : Option J.active.Index) :
    Travel.cost (boosted J.active E.slot (s.p (-14912000))) (J.model D ρ).radii i j =
      (Design.scale J'.active E.slot).cost (i.map e₀) (j.map e₀) :=
  travel_by_section e₀ _ (boosted J'.active E.slot (s.p (-14912000))) _
    (Boost.radii J'.active.angular) (boosted_identity J J' hZ hp hg _)
    (fun a => (model_radii J D ρ a).trans (congrArg radius (angular_identity J J' hZ hp a))) i j

end
end SFM.LiveProgress.Reset.Projection
