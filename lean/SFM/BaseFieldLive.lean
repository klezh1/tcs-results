module

public import SFM.BaseFieldMargin
public import SFM.LiveProgressPressure
import Mathlib.Tactic.Positivity

/-!
# Primary tests on a live frame

The distance in the channel uses the frame's retained worlds and its
distinguished minimizers. Classify a positive family by the angular
coefficient at a representative contact. Other windows in this family
use the same separation and test mode. The second regime needs a sparse
representative set separately for each moving group.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Slab LiveProgress PressureAssembly RestrictionAudit
noncomputable section

variable {α ι σ β Ω I W E : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}
  {A : Frame D r t Ω}

theorem launch_geometry (A : Frame D r t Ω) {V : Finset α} (hV : V.Nonempty) :
    Anchor.Geometry V A.distance := by
  refine ⟨hV, fun i _ => ?_, fun i _ j _ => ?_, fun i _ j _ k _ => ?_⟩
  · simp [Frame.distance, Pressure.disagreement, SlabSlack.Law.mean_const]
  · simp_rw [Frame.distance, Pressure.disagreement, abs_sub_comm (Posterior.bit _ i)]
  · rw [Frame.distance, Frame.distance, Frame.distance, ← SlabSlack.Law.mean_add]
    exact A.ν.mono fun _ _ => abs_sub_le _ _ _

theorem launch_diameter (A : Frame D r t Ω) (i j : α) : A.distance i j ≤ 1 :=
  (A.ν.mono (g := fun _ => 1) (f := fun o => Pressure.disagreement (A.V o).X i j)
    (fun _ _ => Pressure.disagreement_le_one _ _ _)).trans_eq (A.ν.mean_const 1)

variable [Fintype I] [Fintype W] [DecidableEq W] {J : I → Type*}
  {B : A.Windows W} {s : Budget.Scale} {T : Tests E} {h : A.Positive}
  {S : ∀ i, A.Setting (J i)}
  {γ δ Y : Type} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] [Fintype Y]
  {L : Side α ι W γ} {R : Side α ι W δ} {N : ℕ} {g : ℝ}

/-- Branch-specific geometric hypotheses. The support of a matching may
be as small as any nonempty set containing the leaders. -/
inductive Regime (s : Budget.Scale) (B : A.Windows W) (h : A.Positive)
    (L : Side α ι W γ) (R : Side α ι W δ) (a sep P : ℝ) : Prop
  | dense (mode : Two s a sep) (V : Finset α) (C rad : ℝ)
      (nonempty : V.Nonempty) (leaders : ∀ i, D.leader i ∈ V)
      (right : Anchored R D.leader)
      (tiles : TileDiameter R D.leader A.distance (sep/4096))
      (crossing : Crossings s (B.tables h) V A.distance sep C)
      (radius : 4 * ((Nat.clog 2 V.card : ℝ) + 1) ≤ rad)
      (budget : 16 * C * rad ≤ P ^ 2)
  | sparse (mode : ¬ Two s a sep) (support : SparseAnchors s L)

theorem primary_trial (P : B.Recording h S L R Y N g) (launch : P.Launch s T)
    {a sep height U C Q : ℝ} (hN : s.n ≤ (N : ℝ)) (hg : 1 ≤ g)
    (hcount : g ≤ U * s.p 64) (hQ : 1 ≤ Q)
    (ha : a ≤ s.p (-15872000)) (hs : s.p (-32000065) ≤ sep) (hs' : sep ≤ 1)
    (hC : 0 ≤ C) (hC' : C ≤ s.p 1)
    (hh : 0 ≤ height) (hc : height ≤ C * s.p 64 * price s a sep)
    (hl : Anchored L D.leader) (hd : TileDiameter L D.leader A.distance (sep / 4096))
    (ho : Opposite L R D.leader A.distance sep)
    (ht : RetainedTrees s (B.tables h) L D.leader A.distance height)
    (ht' : RetainedTrees s (B.tables h) R D.leader A.distance height)
    (regime : Regime s B h L R a sep Q) :
    B.PrimaryTrial s T h S height (256 * PermutationClock.groupFactor N 1 * U * (4 * C * Q)) := by
  have hnp : 0 < N := by
    exact_mod_cast (zero_lt_one.trans_le (s.one_le.trans hN))
  have hp := (s.positive _).trans_le hs
  have hl' := retained_trees s (F := B.tables h) D.inside ha hp.le hC hC' hc ht
  have hr' := retained_trees s (F := B.tables h) D.inside ha hp.le hC hC' hc ht'
  have hm := primary_margins s hN hs
  cases regime with
  | dense hu V K rad hV hrep hr hd' hm' hrad hsq =>
    have hmode := both_mode s (P.probe s) (launch_geometry A hV) hrep hl hr hd hd' ho hl' hr'
      (launch_diameter A) hp hm.2 hm' hQ hsq hrad
    exact .sample P launch U (4 * C * Q) (wide s Q sep) sep (sep / 4096) (sep / 4096)
      hnp hg (wide_ge s _ _) hh hp (by positivity) (by positivity) hmode hcount
      (wide_cost s ha hp.le hs' hu hQ hC hc) le_rfl
  | sparse hu hsize =>
    have hmode := single_mode s (P.probe s) hsize hl hd ho hl' hr' hm.1
    exact .sample P launch U (4 * C * Q) (thin s) sep (sep / 4096) (sep / 4096)
      hnp hg (thin_ge s) hh hp (by positivity) (by positivity) hmode hcount
      (thin_cost s ha hp.le hu hQ hC hc) le_rfl

end
end SFM.BaseField
