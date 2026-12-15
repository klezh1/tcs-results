module

public import SFM.BaseFieldParities
public import SFM.CompetitorBlocks
import Mathlib.Tactic.Positivity

/-!
# Support of a threshold rectangle and the width of an isolated slab

A strict opposite label belongs to the enlarged cell. A positive sweep
therefore certifies that the enlargement contains a label. If all varying
labels belong to one isolated slab, the full-cut width at that slab
bounds every rectangle, including ones whose common prefix is larger
than the start of the slab.
-/

@[expose] public section
namespace SFM.BaseField.Windows
open Finset Widths Folds Competitor
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]
  {h t : ℝ} {j : ℤ} {q φ : α → ℝ} {f : Finset α → ℝ} {R : Finset ℝ}

theorem in_plus {a : α} (hφ : |φ a| ≤ h/4)
    (hl : lo h j < t) (hu : t ≤ hi h j) (ha : a ∈ Plus q φ t) :
    inside h j (q a) := by
  simp only [Plus, mem_sdiff, mem_upperSet, Pi.add_apply, Pi.sub_apply, not_le] at ha
  constructor <;> linarith only [hl,hu,ha.1,ha.2,(abs_le.mp hφ).2]

theorem in_minus {a : α} (hφ : |φ a| ≤ h/4)
    (hl : lo h j < t) (hu : t ≤ hi h j) (ha : a ∈ Minus q φ t) :
    inside h j (q a) := by
  simp only [Minus, mem_sdiff, mem_upperSet, Pi.add_apply, Pi.sub_apply, not_le] at ha
  constructor <;> linarith only [hl,hu,ha.1,ha.2,(abs_le.mp hφ).1]

theorem occupied (hφ : ∀ a, |φ a| ≤ h/4)
    (hpos : 0 < sweep R (lo h j) (hi h j) (profile f q φ)) :
    ∃ a, inside h j (q a) := by
  by_contra hn
  apply hpos.not_ge
  refine sum_nonpos fun t ht => mul_nonpos_of_nonneg_of_nonpos (levelGap_nonneg _ _) ?_
  by_contra! hp
  obtain ⟨a,ha⟩ := (profile_pair hp).1
  obtain ⟨_,hl,hu⟩ := mem_filter.mp ht
  exact hn ⟨a, in_plus (hφ a) hl hu ha⟩

omit [Fintype α] in
theorem gap_cap {P U X Y : Finset α} {L : ℝ} (hf : IsSubmodular f)
    (hw : WidthCap f P U L) (hpx : P ⊆ X) (hpy : P ⊆ Y)
    (hxu : X ⊆ U) (hyu : Y ⊆ U) : gap f X Y ≤ L := by
  let V := P ∪ (U \ X)
  have h₁ : X ∩ Y ∩ V = P := by
    ext a
    simp only [V, mem_inter, mem_union, mem_sdiff]
    constructor
    · rintro ⟨⟨h',_⟩,hp|⟨_,hn⟩⟩
      · exact hp
      · exact (hn h').elim
    · exact fun ha => ⟨⟨hpx ha,hpy ha⟩,.inl ha⟩
  have h₂ : X ∪ Y ∪ (X ∩ Y ∪ V) = U := by
    apply Subset.antisymm
    · exact union_subset (union_subset hxu hyu)
        (union_subset (inter_subset_left.trans hxu) (union_subset (hpx.trans hxu) sdiff_subset))
    · intro a ha
      by_cases hx : a ∈ X
      · exact mem_union_left _ (mem_union_left _ hx)
      · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨ha,hx⟩)))
  have h₃ : (X ∪ Y) ∩ (X ∩ Y ∪ V) = Y := by
    ext a
    simp only [V, mem_inter, mem_union, mem_sdiff]
    constructor
    · rintro ⟨hx|hy, hxy|hp|hu⟩
      · exact hxy.2
      · exact hpy hp
      · exact (hu.2 hx).elim
      all_goals exact hy
    · intro hy
      refine ⟨.inr hy,?_⟩
      by_cases hx : a ∈ X
      · exact .inl ⟨hx,hy⟩
      · exact .inr (.inr ⟨hyu hy,hx⟩)
  have h' := hf (X ∩ Y) V
  have h'' := hf (X ∪ Y) (X ∩ Y ∪ V)
  rw [h₁] at h'
  rw [h₂,h₃] at h''
  refine le_trans ?_ (hw X hpx hxu)
  change f X + f Y - f (X ∩ Y) - f (X ∪ Y) ≤ f X + f V - f P - f U
  linarith only [h',h'']

/-- The public position of a slab is strictly separated from all other
positions, in the original decreasing order. -/
structure Isolated (q : α → ℝ) (P U : Finset α) (x δ : ℝ) : Prop where
  before : ∀ i ∈ P, x + δ ≤ q i
  across : ∀ i ∈ U, i ∉ P → q i = x
  afterSlab : ∀ i ∉ U, q i ≤ x - δ

variable {P U : Finset α} {x δ L : ℝ}

omit [Fintype α] [DecidableEq α] in
theorem Isolated.mask (hs : Isolated q P U x δ) (hh : 2*h ≤ δ)
    (hx : inside h j x) (hl : lo h j < t) (hu : t ≤ hi h j)
    (v : α → ℝ) (hv : ∀ a, |v a - q a| ≤ h/4) (a : α) :
    (a ∈ P → t ≤ v a) ∧ (t ≤ v a → a ∈ U) := by
  have len : hi h j = lo h j + h := by unfold hi lo; ring
  obtain ⟨hlo,hhi⟩ := hx
  obtain ⟨a₁,a₂⟩ := abs_le.mp (hv a)
  constructor
  · intro ha
    linarith only [hs.before a ha, a₁, a₂, hh, hlo, hu, len]
  · intro ha
    by_contra hn
    linarith only [hs.afterSlab a hn, ha, a₁, a₂, hh, hhi, hl, len]

theorem Isolated.profile_le (hs : Isolated q P U x δ) (hh : 2*h ≤ δ)
    (hx : inside h j x) (hl : lo h j < t) (hu : t ≤ hi h j)
    (hφ : ∀ a, |φ a| ≤ h/4) (hf : IsSubmodular f) (hw : WidthCap f P U L) :
    profile f q φ t ≤ L := by
  have hp := hs.mask hh hx hl hu (q+φ) (fun a => by simpa using hφ a)
  have hm := hs.mask hh hx hl hu (q-φ) (fun a => by simpa using hφ a)
  exact gap_cap hf hw
    (fun a ha => (mem_upperSet _ _ _).mpr ((hp a).1 ha))
    (fun a ha => (mem_upperSet _ _ _).mpr ((hm a).1 ha))
    (fun a ha => (hp a).2 ((mem_upperSet _ _ _).mp ha))
    (fun a ha => (hm a).2 ((mem_upperSet _ _ _).mp ha))

theorem Isolated.sweep_le (hs : Isolated q P U x δ) (hh : 2*h ≤ δ)
    (hx : inside h j x) (hl : lo h j ∈ R) (hu : hi h j ∈ R)
    (hφ : ∀ a, |φ a| ≤ h/4) (hf : IsSubmodular f) (hw : WidthCap f P U L) :
    sweep R (lo h j) (hi h j) (profile f q φ) ≤ h * L := by
  have hn : lo h j ≤ hi h j := by
    obtain ⟨ha,hb⟩ := hx
    unfold hi lo at *
    linarith only [ha,hb]
  have len : hi h j - lo h j = h := by unfold hi lo; ring
  calc
    _ ≤ sweep R (lo h j) (hi h j) (fun _ => L) := by
      refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (levelGap_nonneg _ _)
      obtain ⟨_,ha,hb⟩ := mem_filter.mp ht
      exact hs.profile_le hh hx ha hb hφ hf hw
    _ = _ := by rw [sweep_const hl hu hn, len]

end
end SFM.BaseField.Windows
