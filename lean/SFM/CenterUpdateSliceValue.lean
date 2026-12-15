module

public import SFM.CenterUpdateSliceOrder
public import SFM.LiveProgressSite

/-!
# The local normalized oracle is identical on both ports
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g') {a b : ℝ}

open SlabSlack Kernels

namespace Clean
variable {J J'} (C : Clean J J' a b)
  {γ : Type} [Fintype γ] [DecidableEq γ] (ρ : Labels γ (Fin m))
  {B : Type} [Nonempty B] (e : B ↪ Segment J a b)

local notation "L₀" => slicePort J e
local notation "L₁" => slicePort J' (e.trans C.localEquiv.toEmbedding)

omit [DecidableEq γ] in
theorem port_value (f : Finset γ → ℝ) (U : Finset B) :
    table (compose ρ g.labels) f ((L₀).side U) -
    table (compose ρ g.labels) f ((L₀).side ∅) =
    table (compose ρ g'.labels) f ((L₁).side U) -
    table (compose ρ g'.labels) f ((L₁).side ∅) := by
  simp only [table,sub_sub_sub_cancel_right,C.port_eq ρ e U,C.port_eq ρ e ∅]

variable {ν μ : Law Ω} {f : Ω → Finset γ → ℝ} {K : Finset (Form (Finset γ))}
    {l l' : List (Finset γ)}
    (H : Site ν f K l (compose ρ g.labels) J.active.layout)
    (H' : Site μ f K l' (compose ρ g'.labels) J'.active.layout)
    {β β' : Type*} [LinearOrder β] [LinearOrder β']
    (r : Fin g.size ↪ β) (r' : Fin g'.size ↪ β')

theorem port_visit (o : Ω) (ho : o ∈ ν.support) (ho' : o ∈ μ.support)
    (U : Finset B) :
    (H.visit r o).f ((L₀).side U) - (H.visit r o).f ((L₀).side ∅) =
    (H'.visit r' o).f ((L₁).side U) - (H'.visit r' o).f ((L₁).side ∅) := by
  rw [H.visit_at r o ho,H'.visit_at r' o ho']
  exact C.port_value ρ e (f o) U

end Clean
end
end SFM.LiveProgress.Reset.Projection
