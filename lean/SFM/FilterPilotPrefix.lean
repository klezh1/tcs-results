module
public import SFM.FilterPilotSegment

/-!
# Identifying the selected bands on the full physical set

An atom in only one angular mask must belong to the enlarged window.
An atom in both either belongs to the window or has already entered
the fixed prefix above it. The installed prefix is therefore exactly
the prefix of the full angular rectangle.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot
open Widths Folds Interleave
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (v : Direction (Fintype.card V) d) {j : ℤ}
  (x : Region (width v) j P.layout.q) (hA : 0 < A) (t : ℝ × Fin (phases d))

theorem pilot_masks {i : P.Index} (hi : i ∈ block P.layout (width v) j) :
    let U := R.pilotScene P v x hA t
    let φ := pull R.bank (plateau d) (lift P) v
    (U.label i ∈ U.F ↔ i ∈ upperSet (P.layout.q + φ) t.1) ∧
    (U.label i ∈ U.G ↔ i ∈ upperSet (P.layout.q - φ) t.1) := by
  dsimp only [pilotScene]
  rw [mem_upperSet,mem_upperSet,mem_upperSet,mem_upperSet]
  change (t.1 ≤ (P.layout.q + pull R.bank (plateau d) (lift P) v) (assign x i).val ↔ _) ∧
    (t.1 ≤ (P.layout.q - pull R.bank (plateau d) (lift P) v) (assign x i).val ↔ _)
  rw [assign_val P.layout x hi]
  exact ⟨Iff.rfl,Iff.rfl⟩

variable (hl : lo (width v) j < t.1) (ht : t.1 ≤ hi (width v) j)
include hl ht

theorem pilot_left (i : P.Index) :
    let U := R.pilotScene P v x hA t
    (i ∈ block P.layout (width v) j ∧ U.label i ∈ U.F \ U.G) ↔
      i ∈ Plus P.layout.q (pull R.bank (plateau d) (lift P) v) t.1 := by
  by_cases hi : i ∈ block P.layout (width v) j
  · obtain ⟨ha,hb⟩ := R.pilot_masks P v x hA t hi
    simp only [hi,true_and,mem_sdiff,ha,hb,Plus]
  have hm := pull_bound R.bank (lift P) (plateau_pos d).le (plateau_lt d)
    (Repair.Dyadic.unit_pos d) v i
  exact iff_of_false (fun h => hi h.1) (fun h => hi ((mem_block P.layout i).mpr (in_plus hm hl ht h)))

theorem pilot_right (i : P.Index) :
    let U := R.pilotScene P v x hA t
    (i ∈ block P.layout (width v) j ∧ U.label i ∈ U.G \ U.F) ↔
      i ∈ Minus P.layout.q (pull R.bank (plateau d) (lift P) v) t.1 := by
  by_cases hi : i ∈ block P.layout (width v) j
  · obtain ⟨ha,hb⟩ := R.pilot_masks P v x hA t hi
    simp only [hi,true_and,mem_sdiff,ha,hb,Minus]
  have hm := pull_bound R.bank (lift P) (plateau_pos d).le (plateau_lt d)
    (Repair.Dyadic.unit_pos d) v i
  exact iff_of_false (fun h => hi h.1) (fun h => hi ((mem_block P.layout i).mpr (in_minus hm hl ht h)))

theorem pilot_predecessor :
    let U := R.pilotScene P v x hA t
    let φ := pull R.bank (plateau d) (lift P) v
    prior P.layout (width v) j ∪ cover P.layout.A (U.band (block P.layout (width v) j) 3) =
      (upperSet (P.layout.q + φ) t.1 ∩ upperSet (P.layout.q - φ) t.1).biUnion P.layout.A := by
  let U := R.pilotScene P v x hA t
  let φ := pull R.bank (plateau d) (lift P) v
  have hb (i : P.Index) : |φ i| ≤ width v / 4 :=
    pull_bound R.bank (lift P) (plateau_pos d).le (plateau_lt d) (Repair.Dyadic.unit_pos d) v i
  have he (i : P.Index) : i ∈ preceding (width v) j P.layout.q ∨
      i ∈ U.band (block P.layout (width v) j) 3 ↔
      i ∈ upperSet (P.layout.q + φ) t.1 ∩ upperSet (P.layout.q - φ) t.1 := by
    rw [U.band_both,mem_inter,mem_inter,preceding,mem_upperSet]
    obtain ⟨hm,hp⟩ := abs_le.mp (hb i)
    constructor
    · rintro (hp'|⟨hi,h₁,h₂⟩)
      · rw [mem_upperSet,mem_upperSet,Pi.add_apply,Pi.sub_apply]
        constructor <;> linarith only [ht,hm,hp,hp']
      · obtain ⟨ha,hb'⟩ := R.pilot_masks P v x hA t hi
        exact ⟨ha.mp h₁,hb'.mp h₂⟩
    · rintro ⟨h₁,h₂⟩
      rcases le_or_gt (hi (width v) j + width v / 4) (P.layout.q i) with hu|hu
      · exact .inl hu
      have hv : i ∈ block P.layout (width v) j := by
        rw [mem_upperSet,Pi.add_apply] at h₁
        exact (mem_block P.layout i).mpr ⟨by linarith only [h₁,hl,hp],hu⟩
      obtain ⟨ha,hb'⟩ := R.pilot_masks P v x hA t hv
      exact .inr ⟨hv,ha.mpr h₁,hb'.mpr h₂⟩
  change prior P.layout (width v) j ∪ cover P.layout.A (U.band (block P.layout (width v) j) 3) =
    (upperSet (P.layout.q + φ) t.1 ∩ upperSet (P.layout.q - φ) t.1).biUnion P.layout.A
  ext y
  simp only [prior,mem_union,mem_biUnion,Slab.mem_cover_iff,← he,or_and_right,exists_or]

end
end SFM.LiveProgress.Reset.Design
