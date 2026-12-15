module

public import SFM.PriceTransportReadings
public import SFM.PriceTransportDummy
public import SFM.RestrictionAuditSignedRoute
public import SFM.BaseFieldReceipt

/-!
# Exterior price tests from the same receipts as the slab experiments

The readout is the whole trace of the measured sampler. Its support
is restricted only for proving the geometric and price inequalities.
Both trials belong to the actual gain menu on the ordinary prior.
-/

@[expose] public section
namespace SFM.Prior.Control.Receipts
open Finset InformationCost LiveProgress RestrictionAudit LiveProgress.Reset
open CenterUpdate PriceTransport PriceTransport.Register
open scoped Classical
noncomputable section

variable {n T d : ℕ} {s : Budget.Scale}
    {Ω β σ V κ : Type} [Fintype Ω] [Fintype σ] [Fintype V] [Fintype κ]
    [DecidableEq V] [LinearOrder β] {J : Ground n → Type}
    {M : FiniteMenu.Global n} {x : Ω → {f : SetAt n → ℝ // IsSubmodular f}}
    (B : Type) [Fintype B] {u : Node T Ω J} {hu : u.positive}
    {g : Ground n} {E : Epoch g Ω} {ha : E.admitted (u.rows hu) s}
    {H : Current s V Ω σ κ} {k : κ} {R : Design H k n d}
    {P : H.Active (Fin E.restriction.size)} {r : Fin E.restriction.size ↪ β}
    {C : Site.Reached (supported (u.rows hu) E.keep (E.retained_pos _ s ha))
      (fun a => (x a).val) M.target u.paid E.restriction P.layout}
    {U : C.site.Measurements r (Design.scale P k)} {Y : R.Plans P}
    (D : Receipts M x u hu E R P Y)
    (h : U.frame.Positive)
    (hp : U.frame.PaidTerms M (fun a => (x a).val) u.paid)
    (large : Large s n) (hM : M.Ready)
    (hr : Register.Routes (u.rows hu) (labelsAt x) ((source T Ω J).words (labelsAt x) s n T u)
      (trim (u.rows hu) E.keep) s (E.address ∘ P.layout.leader)
      (boosted P k (s.p (-14912000))) (Boost.radii P.angular))

include hp large hM hr

omit [DecidableEq V] in
theorem exterior {I : Type} (S : U.frame.Setting I)
    (A : Register.Paid s n g.size (fun a => (x a).val) u.paid (S.family h)) :
    ExteriorTest.{0,0,0,0,0,0,0,0,0,0,0,0} s (testsAt M x B s u hu) (S.family h) := by
  let L := E.address ∘ P.layout.leader
  have ht : s.p 1025 * s.p (-1025) = 1 := (s.mul _ _).trans s.pzero
  refine A.launch B hu large.actual g.size_le E.restriction.size_le hM C.site.reply.signs
    (fun o ho => (C.site.reply.same o ho).symm) (hp.theta_aggregate (large.two.trans M.ground_le)) le_rfl ht.ge
    (trim (u.rows hu) E.keep) (trim_pos _ _ (E.retained_pos _ _ ha)) rfl ?_ ?_
    (balancedBits (labelsAt x) L) ?_ (Register.graph _ _ _ _ _ _) (Register.graph_ok _ _ _ _ _ _)
    (fun i j => ⟨_,hr.path i j⟩) hr.distance
  · rw [trim_prob]; exact E.retained_half _ _ ha
  · rw [trim_prob]; exact ha
  · rintro (_|i) o ho
    · simp [indicator,SlabSlack.augment,balancedBits,Movement.flag]
    · exact E.launch_bit C U (P.layout.leader i) o ho

include D in
theorem outside
    (hs : Nonempty (Register.Source s n g.size (fun a => (x a).val) u.paid U.frame)) :
    Outside (ha := ha) B h := by
  obtain ⟨X⟩ := hs
  have hi : Fintype.card P.Index ≤ n :=
    (Fintype.card_le_of_injective P.leader P.leader_injective).trans
      ((Fintype.card_fin _).le.trans E.restriction.size_le)
  have hv (o) (ho : o ∈ U.frame.ν.support) :
      (U.frame.V o).f = RestrictionAudit.table E.restriction.labels (x o).val :=
    (U.table o ho).trans (FiniteMenu.Local.table_eq E.restriction.labels (x o).val)
  refine ⟨exterior (ha := ha) B h hp large hM hr U.frame.reference (X.reference h large),?_⟩
  intro W _ _ A z pay hA hc L hcut hl
  exact exterior (ha := ha) B h hp large hM hr (A.plan.setting pay)
    (X.motion h A z pay E.restriction.labels large E.restriction.size_le hi (by decide)
      hv (D.complete _ (empty_mem _ _)) hA hc L hcut hl)

end
end SFM.Prior.Control.Receipts
