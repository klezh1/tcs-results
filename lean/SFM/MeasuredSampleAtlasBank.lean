module

public import SFM.MeasuredSampleAtlasVector
public import SFM.PriceTransportSeries

/-!
# From a cached bank to the current single-phase draw

All meshes in the trial draw share a phase. The single joint
calibration guarantee conditions on the entire stored bank being
accurate. No old records have to be proved accurate on inputs already
charged to an earlier alarm.
-/

@[expose] public section
namespace SFM.PriceTransport.Model

open Finset MeasuredSample MeasuredSample.Mesh MeasuredSample.Mesh.Bin
open Repair Repair.Phases Repair.Phases.Scores
open scoped Classical
noncomputable section

variable {α β γ ι κ Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [DecidableEq κ] [LinearOrder γ]
    {A : Model α β γ ι Z} {B : Model α β γ κ Z}
    {N m L J R k D : ℕ} {h : History β} {U : Finset α} {t C : ℝ} {a : B.Bank N}

theorem Changes.refreshBank (hm : B.Changes A U D) (hl : 0 ≤ t) (hu : t ≤ 1)
    (hs : B.Banked N L R k h a) (hr : ∀ n ≤ N, A.Ready n t h)
    (u : Rate ι m L J C) (hR : 16 ≤ R) (hk : (L : ℝ)*C ≤ k) :
    ∃ v, Timed h (B.phaseCharge A U N (maxSetup L R k (Rows.cardinal Z)) t)
      (B.phaseCharge A U N (maxSetupBits m L R k (Rows.cardinal Z)) t)
      (Ticket (A.Saved N L R k t)) v ∧
      ∀ f, IsSubmodular f →
        v f (miss (fun y => B.Accurate N L f a → A.Correct N L t f y)) ≤
          B.phaseCharge A U N (Rows.cardinal Z) t * (m : ℝ)^(-C) := by
  obtain ⟨v,hv,ha⟩ := Ticket.vector (N := N+1) (Y := fun i => A.RecordAt i t)
    (h := h) (E := fun i => (A.rows i t).Stored L R k)
    (P := fun i f y => B.Calibrated i L f (a i) → (A.rows i t).Correct L f y)
    (fun n => (B.traces A U n t).card)
    (maxSetup L R k (Rows.cardinal Z)) (maxSetupBits m L R k (Rows.cardinal Z))
    (Rows.cardinal Z) ((m : ℝ)^(-C)) (fun i => Bundle.blank (A.localType i t))
    (fun i => hm.refreshAtlas hl hu (hs i) u hR hk)
  refine ⟨v, Ticket.map hv (F := A.Saved N L R k t) id ?_, ?_⟩
  · intro l hsub y hy
    exact ⟨⟨hl,hu⟩,fun i => ⟨(hr i (Nat.le_of_lt_succ i.isLt)).extend hsub,hy i⟩⟩
  · intro f hf
    refine ((Ticket.expectation hv hf).mono ?_).trans (ha f hf)
    intro y _
    have himp : (∀ i : Fin (N+1), B.Calibrated i L f (a i) → (A.rows i t).Correct L f (y i)) →
        B.Accurate N L f a → A.Correct N L t f y := fun h hg i => h i (hg i)
    unfold miss
    split_ifs <;> norm_num
    exact absurd (himp (by assumption)) (by assumption)

end
end SFM.PriceTransport.Model
