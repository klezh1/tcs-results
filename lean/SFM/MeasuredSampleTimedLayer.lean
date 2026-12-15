module

public import SFM.MeasuredSampleLayer
public import SFM.MeasuredSampleTimedCalibration
public import SFM.MeasuredSampleTimedMinor
public import SFM.PriceTransportTimedPilot
public import SFM.PriceTransportTimedMarks

/-!
# Explicit bounds for a single count group

Besides the bucket draw, the collection branch needs a separating-mask
selection, a grid draw and two endpoint bits. All terms count the
complete run of a physical menu policy.
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh

open Finset SignBase PriceTransport
open scoped Classical
noncomputable section

variable {ι α : Type} [Fintype α] [DecidableEq α] {h : History α}
    {c B : Table α → ℝ} {q b : ℕ}

theorem toss_timed (x : Option ι) (hc : Measured h c) (hb : Measured h B) :
    Timed h 0 1 (discrete α (Bucket.Mark ι)) (fun f g => toss x (c f) (B f) g) := by
  have hu : Public h (fun f => x.map (fun i => (i, decide (0 < c f)))) :=
    ((Measured.zero h).lt hc).map (fun t => x.map (fun i => (i, decide t)))
  exact Timed.ratio hc.abs hb
    (Timed.result (D := discrete α (Bucket.Mark ι)) hu (fun _ _ _ => trivial))
    (Timed.fixed h 0 0 none)

theorem endpoint_timed (x y : Option ι) (hc : Measured h c) (hb : Measured h B) :
    Timed h 0 2 (discrete α (Bucket.Mark ι))
      (fun f g => endpoint ((x,y), c f) (B f) g) := by
  apply (Timed.ratio (Measured.nat h 1) (Measured.nat h 2)
    (toss_timed x hc hb) (toss_timed y hc.neg hb)).congr
  intro f _ g
  norm_num [SampleGrid.Program.fraction, endpoint, min_def, max_def]
  ring

theorem thin_timed {D : PairDraw (Table α) (Option ι)}
    (hp : Timed h q b (reader α (Option ι)) D.payoff) (hb : Measured h B) :
    Timed h q (b+2) (discrete α (Bucket.Mark ι)) (thin D B) := by
  apply hp.post (d := 0) (e := 2) (k := fun z f g => endpoint z (B f) g)
  intro l hl z hz
  exact endpoint_timed _ _ (Measured.form hz.2) (hb.mono hl)

theorem join_timed {A : Table α → ℝ} {v w : Scalar α ι} {u t k e : ℕ}
    (lv : Piece h q A v) (lw : Piece h u B w)
    (hv : Timed h t b (discrete α (Bucket.Mark ι)) v)
    (hw : Timed h k e (discrete α (Bucket.Mark ι)) w) :
    Timed h (max t k) (max b e + 2) (discrete α (Bucket.Mark ι)) (join A B v w) := by
  rw [show 2 = (univ : Finset Bool).card by simp]
  apply Marks.timed
  · intro i _
    cases i
    · exact lw.measured
    · exact lv.measured
  · intro f hf i _
    cases i
    · exact lw.nonneg f hf
    · exact lv.nonneg f hf
  · intro i _
    cases i
    · exact hw.mono (le_max_right _ _) (le_max_right _ _)
    · exact hv.mono (le_max_left _ _) (le_max_left _ _)

variable [Fintype ι] [DecidableEq ι] {β δ : Type} [LinearOrder β] [LinearOrder δ]
    (r : ι → Option ι) (s : ι ↪ β) (t : ι ↪ δ)

def correctionBits (ι : Type) [Fintype ι] := 2 * depth ι + 2 * depth ι + 2

theorem corrected_timed {l : History ι} (hl : reads r s ⊆ l) :
    Timed l (8 * depth ι + 4) (correctionBits ι)
      (discrete ι (Bucket.Mark ι)) (corrected r s t) :=
  thin_timed ((binary r).timed_paid _ _ _ _ _ _ (rational r) hl atoms
    (order_perm s t) (order_length s) _) (charge_measured r s hl)

namespace Bin

variable {p : Bin α ι β δ} {d : ℕ} {a : Record (Option ι)}
    {n L J : ℕ} {C : ℝ}

def layerBits (ι : Type) [Fintype ι] (L J : ℕ) :=
  max (drawBits (Fintype.card ι + 1) L J) (correctionBits ι) + 2

theorem Prepared.adjust_timed (hp : p.Prepared d h a) :
    Timed h (8 * depth ι + 4) (correctionBits ι)
      (discrete α (Bucket.Mark ι)) (p.adjust d) := by
  have hu := (corrected_timed p.rep p.source (gathered p.rep p.target p.source)
    (List.Subset.refl _)).project_discrete (image_mapped hp.reads) (p.panel_sub d)
  simp only [p.panel_table] at hu
  exact hu

theorem Prepared.erase_timed (hp : p.Prepared d h a) (u : Rate ι n L J C) :
    Timed h (sampleCost L J) (drawBits (Fintype.card ι + 1) L J)
      (discrete α (Bucket.Mark ι)) (p.erase d a L J) := by
  obtain ⟨l,hm,hs⟩ := hp.record
  have hu : Measured l (fun x => max 0 (a.eval x)) :=
    (Measured.zero l).max (Measured.form hs)
  have hv := (TimedBuilds.bucket (Bucket.tieRank p.target) J hu u.enough).fixed_compiles
  rw [Fintype.card_option] at hv
  exact Marks.timed_project _ (hv.project_discrete hm (p.route_sub d))

theorem Prepared.layer_timed (hp : p.Prepared d h a) (u : Rate ι n L J C) :
    Timed h (layerCost ι L J) (layerBits ι L J)
      (discrete α (Bucket.Mark ι)) (p.layer d a L J) :=
  join_timed (hp.left u) hp.right (hp.erase_timed u) hp.adjust_timed

end Bin
end
end SFM.MeasuredSample.Mesh

