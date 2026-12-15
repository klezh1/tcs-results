module

public import SFM.InternalPricePilotPass
public import SFM.InternalPricePrograms
public import SFM.RelativeGainStock
public import SFM.RestrictionAudit
public import SFM.MeasuredSample

/-!
# Reading a randomly selected cut in the physical table

Only the selected rectangle needs a bisection policy. The launch
already knows the restriction offset. Physical addresses are obtained
by expanding the labels of the minor, even if the restriction is not
optimal for a table outside the retained support.
-/

@[expose] public section
namespace SFM.InternalPrice.PilotRoute
open Finset Kernels Interleave PriceTransport SampleGrid MeasuredSample
  FiniteMenu FiniteMenu.Simulation
open scoped Classical
noncomputable section

def depth (ι : Type) [Fintype ι] := 2 * Nat.clog 2 (Fintype.card ι)
def calls (ι : Type) [Fintype ι] := 4 * depth ι + 4

variable {α ι : Type} [DecidableEq ι] [Fintype ι]

namespace Cut
variable [DecidableEq α] [Fintype α] (A : ι → Finset α) (c : Cut α ι)
  (hc : c.Valid) (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
  {F : MeasuredSample.Forms α} (hF : rectForms α ⊆ F)

include hc ha hF in
theorem policy (l : History α) :
    ∃ p : Tree (menu F) (Option (Key α ι)) l (calls ι) (depth ι),
      ∀ f, IsSubmodular f → ∀ g, payoff (menu F) f g p = c.mean A f g := by
  let u := Pass.front c.parts c.mask
  let v := Pass.back c.parts c.mask
  have hu : u.Nodup := hc.filter _
  have hv : v.Nodup := hc.filter _
  have h₁ := Nat.clog_mono_right 2 hu.length_le_card
  have h₂ := Nat.clog_mono_right 2 hv.length_le_card
  have hb : SampleGrid.depth u v ≤ depth ι := by
    unfold SampleGrid.depth depth
    omega
  let p := MeasuredSample.sample A hF c.pre u v l
  refine ⟨widen (report (c.choose A) p) (by unfold calls; omega) hb, ?_⟩
  intro f hf g
  rw [payoff_widen, payoff_report]
  exact MeasuredSample.sample_eq A hF _ hf c.pre (Pass.disjoint A _ _ ha) l

variable {n m : ℕ} (G : Global n) (hm : m ≤ n)
  (ρ : RestrictionAudit.Labels (Fin n) (Fin m))
  (T : ι → Finset (Fin m)) (z : Cut (Fin m) ι) (hz : z.Valid)
  (ht : ∀ i j, i ≠ j → Disjoint (T i) (T j))
open RestrictionAudit

include hm hz ht in
theorem physical {paid : List (Finset (Fin n))} (ho : RestrictionAudit.expand ρ ∅ ∈ paid) :
    ∃ p : Tree G.observation (Option (Key (Fin m) ι)) paid (calls ι) (depth ι),
      ∀ x, IsSubmodular x → ∀ g,
        payoff G.observation x g p = z.mean T (RestrictionAudit.table ρ x) g := by
  let e := G.window_project hm (RestrictionAudit.expand ρ)
    (some (RestrictionAudit.expand ρ ∅))
  have hr : rectForms (Fin m) ⊆ G.windows m :=
    (step_subset _ _).trans (subset_totals _ _)
  obtain ⟨p,hp⟩ := z.policy T hz ht hr []
  have he : ∀ a ∈ ([] : History (Fin m)), RestrictionAudit.expand ρ a ∈ paid := by simp
  refine ⟨e.policy he (offset_paid ho) p, ?_⟩
  intro x hx g
  have h : localTable (RestrictionAudit.expand ρ) (some (RestrictionAudit.expand ρ ∅)) x =
      RestrictionAudit.table ρ x := by
    funext i
    simp only [localTable, offset, eval_entry, RestrictionAudit.table]
  refine (e.policy_payoff x g he (offset_paid ho) p).trans ?_
  rw [h]
  exact hp _ (RestrictionAudit.submodular ρ hx) g

end Cut
end
end SFM.InternalPrice.PilotRoute
