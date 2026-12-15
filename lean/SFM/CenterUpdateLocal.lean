module

public import SFM.CenterUpdateLive

/-!
# Expansion and localization at marked positions

Work on the original birth line, including the fixed bits. A slab here
is a treated birth interval. Untreated labels are allowed anywhere off
these intervals. If a mark can come within twenty rejection radii of an
interval, the whole interval is exposed.
-/

@[expose] public section
namespace SFM.CenterUpdate
open Finset Budget
open scoped Classical
noncomputable section

variable {α σ : Type*} {x c c' : α → ℝ} {w g R ζ : ℝ} {Z Z' : Finset α}

/-- The data of the treated birth intervals alone. -/
structure Slabs (σ : Type*) (x : α → ℝ) (w g : ℝ) where
  lo : σ → ℝ
  hi : σ → ℝ
  width : 0 < w
  gap : 0 < g
  lower : ∀ z, w/2 ≤ lo z
  upper : ∀ z, hi z ≤ 1 - w/2
  narrow : ∀ z, hi z - lo z ≤ 6*w/5
  wide : ∀ z, 3*w/4 ≤ hi z - lo z
  apart : ∀ z t, z ≠ t → hi z ≤ lo t ∨ hi t ≤ lo z
  clear : ∀ z i, 4*g ≤ |x i - lo z| ∧ 4*g ≤ |x i - hi z|

structure Positions (x : α → ℝ) (Z : Finset α) (R : ℝ) (c : α → ℝ) : Prop where
  range : ∀ i, 0 ≤ c i ∧ c i ≤ 1
  nearby : ∀ i, |c i - x i| ≤ 3*R
  fixed : ∀ i ∉ Z, c i = x i

theorem Snapshot.Trial.positions {P : Snapshot α} (h : P.Trial c) :
    Positions P.birth P.marked P.R c := ⟨h.range,h.nearby,h.fixed⟩

namespace Slabs
variable (B : Slabs σ x w g)

def mid (z : σ) := (B.lo z + B.hi z) / 2

def inside (z : σ) (i : α) := B.lo z ≤ x i ∧ x i ≤ B.hi z

def safe (Z : Finset α) (R : ℝ) (z : σ) :=
  ∀ i ∈ Z, x i + 20*R < B.lo z ∨ B.hi z + 20*R < x i

def holds (Z : Finset α) (R : ℝ) (i : α) (z : σ) := B.inside z i ∧ B.safe Z R z

def tag (Z : Finset α) (R : ℝ) (i : α) :=
  if h : ∃ z, B.holds Z R i z then some h.choose else none

def score (Z : Finset α) (R : ℝ) (c : α → ℝ) (i : α) :=
  (B.tag Z R i).elim (c i) B.mid

def angle (Z : Finset α) (R : ℝ) (c : α → ℝ) (round : ℝ → ℝ) (i : α) :=
  round (B.score Z R c i)

theorem mid_inside (z : σ) :
    B.lo z + 3*w/8 ≤ B.mid z ∧ B.mid z ≤ B.hi z - 3*w/8 := by
  unfold mid
  constructor <;> linarith only [B.wide z]

theorem inside_clear {z : σ} {i : α} (h : B.inside z i) :
    B.lo z + 4*g ≤ x i ∧ x i ≤ B.hi z - 4*g := by
  obtain ⟨hl,hu⟩ := B.clear z i
  rw [abs_of_nonneg (sub_nonneg.mpr h.1)] at hl
  rw [abs_of_nonpos (sub_nonpos.mpr h.2)] at hu
  constructor <;> linarith only [hl,hu]

theorem unique {z t : σ} {i : α} (h : B.inside z i) (h' : B.inside t i) : z = t := by
  by_contra hn
  obtain ⟨hl,hu⟩ := B.inside_clear h
  rcases B.apart z t hn with hh | hh <;> linarith only [hl,hu,hh,h'.1,h'.2,B.gap]

theorem tag_some {i : α} {z : σ} : B.tag Z R i = some z ↔ B.holds Z R i z := by
  unfold tag
  split
  · rename_i h
    constructor
    · intro ht
      rw [← Option.some.inj ht]
      exact h.choose_spec
    · intro hh
      exact congrArg some (B.unique h.choose_spec.1 hh.1)
  · rename_i h
    exact ⟨fun hh => (by cases hh),fun hh => (h ⟨_,hh⟩).elim⟩

theorem unmarked (hR : 0 ≤ R) {i : α} {z : σ} (h : B.holds Z R i z) : i ∉ Z := by
  intro hi
  rcases h.2 i hi with ht | ht <;> linarith only [ht,h.1.1,h.1.2,hR]

theorem score_some {i : α} {z : σ} (h : B.holds Z R i z) :
    B.score Z R c i = B.mid z := by rw [score,B.tag_some.mpr h]; rfl

theorem score_none {i : α} (h : B.tag Z R i = none) :
    B.score Z R c i = c i := by rw [score,h]; rfl

theorem score_range (h : Positions x Z R c) (i : α) :
    0 ≤ B.score Z R c i ∧ B.score Z R c i ≤ 1 := by
  cases ht : B.tag Z R i with
  | none => rw [B.score_none ht]; exact h.range i
  | some z =>
    rw [B.score_some (B.tag_some.mp ht)]
    obtain ⟨hl,hu⟩ := B.mid_inside z
    constructor <;> linarith only [hl,hu,B.lower z,B.upper z,B.width]

theorem score_near (hR : 0 ≤ R) (h : Positions x Z R c) (i : α) :
    |B.score Z R c i - c i| ≤ w := by
  cases ht : B.tag Z R i with
  | none => rw [B.score_none ht, sub_self, abs_zero]; exact B.width.le
  | some z =>
    have hz := B.tag_some.mp ht
    rw [B.score_some hz, h.fixed _ (B.unmarked hR hz)]
    unfold mid
    apply abs_le.mpr
    constructor <;> linarith only [hz.1.1,hz.1.2,B.narrow z,B.width]

theorem angle_near (hR : 0 ≤ R) (h : Positions x Z R c) {round : ℝ → ℝ}
    (hf : ∀ y, 0 ≤ y → y ≤ 1 → |round y - y| ≤ ζ) (i : α) :
    |B.angle Z R c round i - c i| ≤ ζ + w :=
  (abs_sub_le _ (B.score Z R c i) _).trans
    (add_le_add (hf _ (B.score_range h i).1 (B.score_range h i).2) (B.score_near hR h i))

/-- Before angular rounding the individual positions on either side
of each surviving boundary retain their birth clearance. -/
theorem boundary (hR : g ≤ R) (h : Positions x Z R c) {z : σ} (hz : B.safe Z R z)
    (i : α) :
    (x i < B.lo z → c i ≤ B.lo z - 4*g) ∧
    (B.hi z < x i → B.hi z + 4*g ≤ c i) ∧
    (B.inside z i → c i = x i) := by
  by_cases hi : i ∈ Z
  · have hh := abs_le.mp (h.nearby i)
    rcases hz _ hi with he | he <;>
      refine ⟨fun h₁ => ?_,fun h₂ => ?_,fun h₃ => ?_⟩ <;>
      first | exact (B.unmarked (B.gap.le.trans hR) ⟨h₃,hz⟩ hi).elim
            | linarith only [h₁,he,hh.1,hh.2,hR,B.gap,B.wide z,B.width]
            | linarith only [h₂,he,hh.1,hh.2,hR,B.gap,B.wide z,B.width]
  rw [h.fixed _ hi]
  obtain ⟨hl,hu⟩ := B.clear z i
  refine ⟨fun h₁ => ?_,fun h₂ => ?_,fun _ => rfl⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h₁.le)] at hl
    linarith only [hl]
  · rw [abs_of_nonneg (sub_nonneg.mpr h₂.le)] at hu
    linarith only [hu]

theorem far_tag (hR : w ≤ R) (hZ : Z ⊆ Z') {i : α}
    (hi : ∀ j ∈ Z', 24 * R < |x i - x j|) : B.tag Z R i = B.tag Z' R i := by
  have hs {z : σ} (hi' : B.inside z i) : B.safe Z' R z := by
    intro j hj
    by_contra! he
    have hh : |x i - x j| ≤ 24*R := by
      apply abs_le.mpr
      constructor <;> linarith only [he.1,he.2,hi'.1,hi'.2,B.narrow z,B.width,hR]
    exact not_lt_of_ge hh (hi j hj)
  cases ht : B.tag Z' R i with
  | some z =>
    have hh := B.tag_some.mp ht
    exact B.tag_some.mpr ⟨hh.1,fun j hj => hh.2 j (hZ hj)⟩
  | none =>
    cases ht' : B.tag Z R i with
    | none => rfl
    | some z =>
      have hh := B.tag_some.mp ht'
      have he := (B.tag_some (Z := Z') (R := R)).mpr ⟨hh.1,hs hh.1⟩
      rw [ht] at he
      cases he

theorem far_unmarked (hR : 0 ≤ R) {i : α}
    (hi : ∀ j ∈ Z, 24 * R < |x i - x j|) : i ∉ Z := by
  intro hj
  have hh := hi _ hj
  rw [sub_self,abs_zero] at hh
  linarith only [hh,hR]

/-- A key records the location in the birth partition, an individual
position for tie breaking and the selected class representative. -/
def key (Z : Finset α) (R : ℝ) (c : α → ℝ) (rep : α → α) (i : α) :=
  (B.tag Z R i, c i, rep i)

theorem changed (hR : w ≤ R) (hZ : Z ⊆ Z') (h : Positions x Z R c)
    (h' : Positions x Z' R c') {rep rep' : α → α}
    (hr : ∀ i ∉ Z, rep i = i) (hr' : ∀ i ∉ Z', rep' i = i)
    {round : ℝ → ℝ} (hf : ∀ y, 0 ≤ y → y ≤ 1 → |round y - y| ≤ ζ) (hζ : ζ ≤ w)
    (i : α) (hi : B.angle Z R c round i ≠ B.angle Z' R c' round i ∨
      B.key Z R c rep i ≠ B.key Z' R c' rep' i) :
    ∃ j ∈ Z', |B.angle Z R c round i - x j| ≤ 32*R ∧
      |B.angle Z' R c' round i - x j| ≤ 32*R := by
  have h₀ := B.width.le.trans hR
  have near : ∃ j ∈ Z', |x i - x j| ≤ 24*R := by
    by_contra! hn
    have hn' := far_unmarked h₀ hn
    have hn₀ : i ∉ Z := fun a => hn' (hZ a)
    have ht := B.far_tag hR hZ hn
    rcases hi with ht' | ht'
    · exact ht' (by rw [angle,angle,score,score,ht,h.fixed _ hn₀,h'.fixed _ hn'])
    · exact ht' (by rw [key,key,ht,h.fixed _ hn₀,h'.fixed _ hn',hr _ hn₀,hr' _ hn'])
  obtain ⟨j,hj,hn⟩ := near
  have aux {Y : Finset α} {a : α → ℝ} (ha : Positions x Y R a) :
      |B.angle Y R a round i - x j| ≤ 32*R := by
    linarith only [abs_sub_le (B.angle Y R a round i) (a i) (x j),
      abs_sub_le (a i) (x i) (x j),B.angle_near h₀ ha hf i,ha.nearby i,hn,hR,hζ,h₀]
  exact ⟨j,hj,aux h,aux h'⟩

end Slabs
end
end SFM.CenterUpdate
