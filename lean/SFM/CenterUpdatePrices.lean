module

public import SFM.CenterUpdateEvaluates
public import SFM.PriorPrice

/-!
# One sampler serves every ordinary visit before the next reset
-/

@[expose] public section
namespace SFM.Prior.Control.MemoryAt.View
open Finset Slab SlabSlack RestrictionAudit InformationCost LiveProgress Kernels FiniteMenu
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (Projection mesh)
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale} {G : Grid s n}
    {g : Ground n} {X : ι → SetAt n} {b : ℕ}
    {A W A' : MemoryAt s G ι g} (P : View X b A W) (Q : View X b A' W)
    (h : Large s n) (hg : A.E.live = A'.E.live)
    {ν : Law ι} {f : ι → Finset (Fin n) → ℝ} {K : Finset (Form (Finset (Fin n)))}
    {l : List (Finset (Fin n))}
    (H : Site ν f K l (compose g.labels A'.E.live.labels) Q.projection.active.layout)
    (r : Fin A'.E.live.size ↪ ℕ)

local notation "t₀" => Reset.Design.scale Q.projection.active Q.birth.slot
local notation "w₀" => Reset.Design.both (Q.design h) Q.projection.active

include hg in
theorem evaluates :
    ∃ e : P.projection.active.Index ≃ Q.projection.active.Index,
      ∀ i ∈ ν.support, Evaluates (P.board h)
        (Reset.boosted P.projection.active P.birth.slot (s.p (-14912000)))
        t₀ e w₀ (f i) (H.visit r i) := by
  let he := P.same_birth Q
  let φ : Observe (s := s) ι g A.E.live Prop := fun {E _ _ _ _} J D =>
    ∃ e : J.active.Index ≃ Q.projection.active.Index,
      ∀ i ∈ ν.support, Evaluates (J.model D g.labels)
        (Reset.boosted J.active E.slot (s.p (-14912000))) t₀ e w₀ (f i) (H.visit r i)
  refine (P.reduce Q he h φ).mpr ?_
  exact ⟨_, Reset.Projection.evaluates (P.project Q he) Q.projection (P.same_marks Q)
    (P.same_position Q he) hg (P.resident Q he h) (Q.design h) (P.same_bank Q he h)
    (P.same_auxiliary Q he h) g.labels H r⟩

end
end SFM.Prior.Control.MemoryAt.View
