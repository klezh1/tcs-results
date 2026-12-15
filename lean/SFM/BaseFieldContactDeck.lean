module
public import SFM.InternalPricePrimaryRecord
public import SFM.BaseFieldCrowded
public import SFM.BaseFieldProbe

/-!
# Simultaneous primary pressure bounds

Compression and reordering never move a leader outside its mathematical
cell. All selected intratile and opposite comparisons therefore use the
same contact certificates. In the single-sided case the finite support
is just the image of that cell under the leader map.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot
open Widths RestrictionAudit
open scoped Classical
noncomputable section

variable {V Ω σ κ α β W : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] [Fintype W] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (U : Frame P.layout r (scale P k) Ω)
  (v : Direction (Fintype.card V) d) (index : W → CellIndex v)
  (Z : ∀ a, R.offerAt P U ⟨v,index a⟩)
  (x : ∀ a, Region (width v) (index a) P.layout.q)
  (hA : 0 < A) (phase : W → Fin (phases d))
  (T : ∀ a, (R.scenes P U (fun b => ⟨v,index b⟩) Z x hA phase a).Design
    (block P.layout (width v) (index a)))
  (D : Deck T P.leader)
  {j : ContactIndex n} {a : W → ℝ}
  (hc : ∀ w, R.Contact P U ⟨v,index w⟩ (Z w) j (a w))
include hc

theorem primary_opposite :
    RestrictionAudit.Opposite D.left.side D.right.side P.leader U.distance (contactScale j) := by
  have he := R.primary_align P U (fun w => ⟨v,index w⟩) Z x hA phase
  apply D.opposite
  intro w i hi hi' l hl hl'
  exact (hc w).across i ((he.left w i).mp ⟨hi,hi'⟩) l ((he.right w l).mp ⟨hl,hl'⟩)

theorem primary_tiles (hr : P.OnRows U) (hB : 16384 * contactFactor d * s.p 64 * distortion V ≤ A) :
    TileDiameter D.left.side P.leader U.distance (contactScale j / 4096) ∧
    TileDiameter D.right.side P.leader U.distance (contactScale j / 4096) := by
  let B := R.scenes P U (fun w => ⟨v,index w⟩) Z x hA phase
  have hh : ∀ w, ∀ i ∈ block P.layout (width v) (index w),
      ∀ l ∈ block P.layout (width v) (index w), (B w).cost i l ≤ (B w).C * (B w).u →
      U.distance (P.leader i) (P.leader l) ≤ contactScale j / 4096 := by
    intro w i hi l hl hd
    refine (hc w).tile hr (Nat.cast_pos.mpr hA) hB ((mem_block P.layout i).mp hi) ?_
    change boosted P k (s.p (-14912000)) (assign (x w) i).val (assign (x w) l).val ≤
      distortion V * (width v / A) at hd
    rw [assign_val P.layout _ hi, assign_val P.layout _ hl, ← mul_div_assoc] at hd
    have he : H.G.base (P.mark i) (P.mark l) ≤ edge H.G.base H.q (P.mark i) (P.mark l) :=
      le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (by norm_num))
    exact he.trans ((le_max_left _ _).trans hd)
  exact ⟨D.left_tiles hh,D.right_tiles hh⟩

theorem primary_sparse_anchors (h : Crowded H) (hm : ∀ w, ¬ Two s (a w) (contactScale j)) :
    SparseAnchors s D.left.side := by
  intro g
  let S := (block P.layout (width v) (index g.1)).toFinset
  have hs : S.card ≤ ⌈s.p 31680000⌉₊ :=
    (hc g.1).sparse h (hm _) S (fun i hi => (mem_block P.layout i).mp (List.mem_toFinset.mp hi))
  refine ⟨S.image P.leader, card_image_le.trans hs, ?_⟩
  intro u
  obtain ⟨i,hi,he⟩ := D.left.anchored g u
  exact mem_image.mpr ⟨i,List.mem_toFinset.mpr (D.left_key g u hi hi).2.1,he.symm⟩

end
end SFM.LiveProgress.Reset.Design

