module

public import SFM.PriceTransportModel

/-!
# A single mesh of the physical absolute-price algorithm

The tie sampler returns the difference between the original base
and the source order used by the binned sampler. Their weighted
mixture therefore recovers the original active group prices. The
history certificate for each count and each tie is given explicitly.
-/

@[expose] public section
namespace SFM.PriceTransport.Model
open Finset MeasuredSample Repair Repair.Phases Repair.Phases.Scores SignBase CountSort
open MeasuredSample.Mesh MeasuredSample.Mesh.Bin
open scoped Classical
noncomputable section

variable {α β γ ι Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder γ]
    (A : Model α β γ ι Z)

abbrev RecordAt (n : ℕ) (t : ℝ) := Bundle.Records (A.localType n t)

structure Ready (n : ℕ) (t : ℝ) (h : History β) : Prop where
  covers : (A.after n).Covers A.images t h.toFinset
  ties : Tie.batch (A.before n) t A.priority A.resolve A.proj ⊆ h.toFinset

def tieCost (n : ℕ) (t : ℝ) := Tie.capAt A.priority A.resolve (A.before n) t A.proj A.now
def tieDraw (n : ℕ) (t : ℝ) := Tie.correction A.priority A.resolve (A.before n) t A.proj
  (A.after n) A.index (A.rows n t).rep

def amount (n : ℕ) (t : ℝ) (a : A.RecordAt n t) (L J : ℕ) (f : Table β) :=
  (A.rows n t).bill a L J f + A.tieCost n t f
def mark (n : ℕ) (t : ℝ) (a : A.RecordAt n t) (L J : ℕ) :=
  MeasuredSample.Mesh.join ((A.rows n t).bill a L J) (A.tieCost n t)
    ((A.rows n t).draw a L J) (A.tieDraw n t)

def calls (α : Type) [Fintype α] (L J : ℕ) := max (maxCalls L J) (8 * depth α + 4)
def bits (α ι Z : Type) [Fintype α] [Fintype ι] [Fintype Z] (m L J : ℕ) :=
  max (maxBits m L J (Rows.cardinal Z) + Fintype.card ι)
    (correctionBits α + Fintype.card ι) + 2
def multiplier (α Z : Type) [Fintype α] [Fintype Z] (L J : ℕ) :=
  (maxFactor L J (Rows.cardinal Z) + 1) * (2 * Tie.inflation α + 1)

theorem multiplier_nn (α Z : Type) [Fintype α] [Fintype Z] (L J : ℕ) :
    0 ≤ multiplier α Z L J := by
  have hm := maxFactor_nonneg L J (Rows.cardinal Z)
  unfold multiplier Tie.inflation logFactor
  positivity

variable {A} {n m L R k J : ℕ} {t C : ℝ} {h : History β} {f : Table β}
    {a : A.RecordAt n t} (hr : A.Ready n t h)

include hr

theorem Ready.tie :
    Piece h (8 * depth α + 4) (A.tieCost n t) (A.tieDraw n t) := by
  obtain ⟨hm,hp⟩ := Tie.stage_paid (A.collapse n) hr.ties A.sub (A.rows n t).rep
  exact ⟨hm,Tie.nonnegative A.sub _ _ _ _ _, hp.compiles⟩

theorem Ready.tie_timed :
    Timed h (8 * depth α + 4) (correctionBits α + Fintype.card ι)
      (discrete β (Bucket.Mark ι)) (A.tieDraw n t) := by
  have hu : Fintype.card (Tie.Occupied A.now) ≤ Fintype.card ι := by
    rw [Fintype.card_coe]
    exact card_image_le.trans_eq card_univ
  exact (Tie.stage_paid (A.collapse n) hr.ties A.sub (A.rows n t).rep).2.mono
    le_rfl (Nat.add_le_add_left hu _)

variable (hl : 0 ≤ t) (hu : t ≤ 1) (hf : IsSubmodular f)
include hl hu

include hf in
theorem Ready.tie_value (i : ι) :
    A.tieDraw n t f (Bucket.value (A.tieCost n t f) i) =
      Travel.group (A.rows n t).rep (A.reference f) i -
      Travel.group (A.rows n t).rep ((A.rows n t).arranged f) i :=
  Tie.stage_exact (A.collapse n) A.section_eq A.resolve_eq (A.old_balanced n)
    hl hu hr.ties A.sub A.radii hf i

variable (u : Rate ι m L J C) (hs : (A.rows n t).Stored L R k h a)
include u hs

theorem Ready.paid :
    Piece h (calls α L J) (A.amount n t a L J) (A.mark n t a L J) :=
  ((A.rows n t).paid u (A.balanced n) hl hu (A.plain n) hr.covers hs).add hr.tie

theorem Ready.timed :
    Timed h (calls α L J) (bits α ι Z m L J)
      (discrete β (Bucket.Mark ι)) (A.mark n t a L J) := by
  have hp := (A.rows n t).paid u (A.balanced n) hl hu (A.plain n) hr.covers hs
  have ht := (A.rows n t).timed u (A.balanced n) hl hu (A.plain n) hr.covers hs
  exact join_timed hp hr.tie
    (ht.mono le_rfl (Nat.add_le_add_left (A.rows n t).size _)) hr.tie_timed

variable (ha : (A.rows n t).Correct L f a)
include hf ha

theorem Ready.accuracy :
    (∑ i, |Travel.group (Mesh.rep A.rank A.radii A.fields n t) (A.reference f) i -
      A.mark n t a L J f (Bucket.value (A.amount n t a L J f) i)|) ≤
        (m : ℝ)^(-C) * A.amount n t a L J f :=
  Correction.accuracy
    ((A.rows n t).paid u (A.balanced n) hl hu (A.plain n) hr.covers hs) hr.tie hf
    (by positivity)
    ((A.rows n t).accuracy u (A.balanced n) hl hu (A.plain n) hr.covers hs hf ha)
    (hr.tie_value hl hu hf)

omit hs in
theorem Ready.bound :
    A.amount n t a L J f ≤ multiplier α Z L J *
      Mesh.expense A.rank A.radii A.center A.live (A.table f) (A.reference f) A.tieValues n t := by
  have he := hr.tie_value hl hu hf
  have hd := Correction.shifted (realized hr.tie.paid hf) (hr.tie.nonneg f hf) he
  have hm := (A.rows n t).bound u (A.balanced n) hl hu (A.plain n) hf ha
  have ht := Tie.stage_charge (A.collapse n) A.section_eq A.resolve_eq (A.old_balanced n)
    A.sub A.pos A.priority t hl hu hf
  have ht' := hr.tie.nonneg f hf
  have hz : 0 ≤ LiveProgress.Ties.energy A.center A.live (A.table f) A.tieValues n t := by
    unfold LiveProgress.Ties.energy
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    let a := LiveProgress.Ties.restricted A.center A.live (A.tieValues i)
    let X := Mesh.allMasks a n t j
    have hw := minor_submodular (LiveProgress.Ties.labels A.center (A.tieValues i))
      (A.submodular hf) (Folds.above A.center (A.tieValues i)) X Xᶜ
    rw [union_compl,inter_compl] at hw
    unfold Competitor.cutWidth
    unfold X a at hw
    linarith only [hw]
  exact Correction.estimate hd (CountSort.energy_nonneg _ (A.isBase hf)) hz
    (maxFactor_nonneg _ _ _) (by unfold Tie.inflation logFactor; positivity) hm ht

end
end SFM.PriceTransport.Model
