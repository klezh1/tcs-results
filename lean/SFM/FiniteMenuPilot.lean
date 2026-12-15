module

public import SFM.FiniteMenuPilotForms
public import SFM.FiniteMenuProjectedLaw

/-!
# The absolute pilot on a minor under the original menu

Each launch is a policy on the original addresses. Its scalar output is
a paid rational affine form already listed for later arithmetic. The
joint law and every all-leaf property of the specified pilot are inherited
without a query or signal surcharge for the projection.
-/

@[expose] public section
namespace SFM.FiniteMenu.Global

open Finset Kernels MeasuredSample SampleGrid Bucket Simulation Catalogue
open scoped Classical
noncomputable section

variable {n m L R k j : ℕ} (P : Global n) {δ : Type} [LinearOrder δ]
  {h : List (Addr n)}

abbrev PilotAnswer (n m : ℕ) := Form (Addr n) × Mark (Fin m)

abbrev PilotPolicy (P : Global n) (m L R k j : ℕ) (h : List (Addr n)) :=
  Menu.Signs P.withPilots.I → Tree P.withPilots.observation (PilotAnswer n m) h
    (pilotCost L R k j) (Pilot.signals (Fin m) L R k j)

def PilotPaid (t : P.PilotPolicy m L R k j h) :=
  ∀ v, Safe (fun l c => c.1.Supported l ∧ c.1 ∈ P.withPilots.measured) (t v)

def PilotLaw (s : Fin m ↪ δ) (t : P.PilotPolicy m L R k j h) (x : Addr n → ℝ)
    (f : Addr m → ℝ) : Prop :=
  (∀ g, payoff P.withPilots.observation x (g ∘ atTable x)
      (t (observe P.withPilots.target x h)) = Program.mean f g (Bucket.pilot s L R k j)) ∧
  ∀ T, Bucket.Every f T (Bucket.pilot s L R k j) →
    EveryLeaf P.withPilots.observation x (T ∘ atTable x)
      (t (observe P.withPilots.target x h))

theorem projected_pilot (hm : m ≤ n) (s : Fin m ↪ δ) (hs : m ≤ 2^L)
    (hl : L ≤ P.bound) (hr : R ≤ P.bound) (hk : k ≤ P.bound) (hj : j ≤ P.bound)
    (φ : Addr m → Addr n) (o : Option (Addr n)) (ho : (offset o).Supported h) :
    ∃ t : P.PilotPolicy m L R k j h, P.PilotPaid t ∧
      ∀ x, IsSubmodular (localTable φ o x) → P.PilotLaw s t x (localTable φ o x) := by
  have hsize : Fintype.card (Fin m) ≤ 2 ^ L := by simpa using hs
  have e := P.withPilots.pilot_project hm hl hr hk hj φ o
  obtain ⟨t,ht,hpay⟩ := realize_with_output e (l := []) (by simp) ho
    (PilotForms.chosen (Pilot.order s) hsize R k j) (PilotForms.law s hsize R k j)
  refine ⟨t,fun v => ?_,hpay⟩
  have hout := PilotForms.outputs (Pilot.order s) hsize hl hr hk hj
  exact safe_implies (ht v) (fun _ _ hc => ⟨hc.1, P.minor_outputs hm (projections_mono hout hc.2)⟩)

/-- On an actual pinned or identified minor, normalization is paid once
in the initial history. The local submodularity hypothesis is discharged. -/
theorem minor_pilot (hm : m ≤ n) (s : Fin m ↪ δ) (hs : m ≤ 2^L)
    (hl : L ≤ P.bound) (hr : R ≤ P.bound) (hk : k ≤ P.bound) (hj : j ≤ P.bound)
    (ρ : RestrictionAudit.Labels (Fin n) (Fin m)) (ho : RestrictionAudit.expand ρ ∅ ∈ h) :
    ∃ t : P.PilotPolicy m L R k j h, P.PilotPaid t ∧
      ∀ x, IsSubmodular x → P.PilotLaw s t x (RestrictionAudit.table ρ x) := by
  obtain ⟨t,ht,hpay⟩ := P.projected_pilot hm s hs hl hr hk hj
    (RestrictionAudit.expand ρ) (some (RestrictionAudit.expand ρ ∅)) (offset_paid ho)
  refine ⟨t,ht,fun x hx => ?_⟩
  specialize hpay x
  rw [Local.table_eq] at hpay
  exact hpay (RestrictionAudit.submodular ρ hx)

end
end SFM.FiniteMenu.Global
