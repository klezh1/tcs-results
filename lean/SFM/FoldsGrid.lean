module

public import SFM.FoldsStrip

/-!
# Summing sparse strip errors

Use the weak positive mask and the strict negative mask at each boundary.
An endpoint correction then telescopes exactly between adjoining strips.
The total error is paid for by the residuals of the actual measured masks,
including single cells with no approximation error.
-/

@[expose] public section

namespace SFM.Folds

open Finset Widths

noncomputable section

variable {R : Finset ℝ} {a d l t r θ c ε : ℝ}

/-- A cell or a strip whose width is small relative to both margins. -/
structure Admissible (R : Finset ℝ) (a d ε l t : ℝ) : Prop where
  left : l ∈ R
  right : t ∈ R
  lo : a ≤ l
  lt : l < t
  hi : t ≤ d
  mesh : (∀ s ∈ R, l < s → t ≤ s) ∨
    (t - l ≤ ε * (l - a) ∧ t - l ≤ ε * (d - t))

/-- When the margin is zero, the strip must have zero pointwise error.
This avoids any use of the field values on the other side of a run boundary. -/
private theorem pay_drop {L m D F : ℝ} (hL : 0 < L) (hm : 0 ≤ m) (hε : 0 ≤ ε)
    (hD : 0 ≤ D) (hcase : D = 0 ∨ L ≤ ε * m) (hbound : 0 < m → D ≤ F) :
    L * D ≤ ε * m * F := by
  rcases hm.eq_or_lt with h | h
  · subst m
    rw [mul_zero, zero_mul]
    rcases hcase with heq | hle
    · rw [heq, mul_zero]
    · rw [mul_zero] at hle
      exact (hL.not_ge hle).elim
  · have hf := hbound h
    have hprod := mul_nonneg hε hm
    rcases hcase with heq | hle
    · rw [heq, mul_zero]
      exact mul_nonneg hprod (hD.trans hf)
    · exact (mul_le_mul_of_nonneg_right hle hD).trans (mul_le_mul_of_nonneg_left hf hprod)

variable {α : Type*} [Fintype α] {f : Finset α → ℝ} {g q φ : α → ℝ}

/-- The signed endpoint term, nonpositive at the left end of a run and
nonnegative at its right end. -/
def correction (f : Finset α → ℝ) (g q φ : α → ℝ) (a d ε y : ℝ) : ℝ :=
  ε * ((y - a) * Widths.residual f g (upperSet (q + φ) y) -
       (d - y) * Widths.residual f g (above (q - φ) y))

variable [DecidableEq α]

private theorem point_error (hf : IsSubmodular f) (he : f ∅ = 0) (hg : IsBase f g)
    (hq : lovasz f q = ∑ i, q i * g i) (hgrid : Grid R q φ)
    (hr : Run q φ a d c) (hs : Admissible R a d ε l t) (hε : 0 ≤ ε)
    (hlθ : l < θ) (hθt : θ ≤ t) :
    (t - l) * (profile f q φ θ - measured f q φ l t) ≤
      ε * ((t - l) * charge f g q φ l t) +
        correction f g q φ a d ε l - correction f g q φ a d ε t := by
  let e := Widths.residual f g
  let F := fun y => e (upperSet (q + φ) y)
  let G := fun y => e (above (q - φ) y)
  let Gθ := e (upperSet (q - φ) θ)
  have hrect := hr.rectifies hs.lo hlθ hθt hs.hi
  obtain ⟨hA, hB, _⟩ := hrect.error (submodular_residual hf g) (residual_nonneg hg)
    (above_tight hf he hg hq _) (upper_tight hf he hg hq _)
  have hcases :
      (F θ - F t = 0 ∨ t - l ≤ ε * (l - a)) ∧
      (Gθ - G l = 0 ∨ t - l ≤ ε * (d - t)) := by
    rcases hs.mesh with hcell | hsize
    · obtain ⟨hp, hm⟩ := hgrid.cell_masks hcell hlθ hθt
      exact ⟨.inl (sub_eq_zero.mpr (congrArg e hp)), .inl (sub_eq_zero.mpr (congrArg e hm))⟩
    · exact ⟨.inr hsize.1, .inr hsize.2⟩
  have hp : (t - l) * (F θ - F t) ≤ ε * (l - a) * (F l - F t) := by
    apply pay_drop (sub_pos.mpr hs.lt) (sub_nonneg.mpr hs.lo) hε (sub_nonneg.mpr hA) hcases.1
    intro hm
    exact sub_le_sub (plus_mono hf he hg hq hr (sub_pos.mp hm) hlθ.le (hθt.trans hs.hi)) le_rfl
  have hm : (t - l) * (Gθ - G l) ≤ ε * (d - t) * (G t - G l) := by
    apply pay_drop (sub_pos.mpr hs.lt) (sub_nonneg.mpr hs.hi) hε (sub_nonneg.mpr hB) hcases.2
    intro hmargin
    have hleft := hs.lo.trans_lt hlθ
    have hright := minus_right_limit hf he hg hq hr (hleft.trans_le hθt) (sub_pos.mp hmargin)
    exact sub_le_sub ((minus_mono hf he hg hq hr hleft hθt hs.hi).trans hright) le_rfl
  have hpt : profile f q φ θ - measured f q φ l t ≤ F θ + Gθ - (F t + G l) :=
    (strip hf he hg hq hr hs.lo hlθ hθt hs.hi).2.2.1
  change _ ≤ ε * ((t - l) * (F t + G l)) + ε * ((l - a) * F l - (d - l) * G l) -
    ε * ((t - a) * F t - (d - t) * G t)
  linarith only [hp, hm, mul_le_mul_of_nonneg_left hpt (sub_nonneg.mpr hs.lt.le)]

private theorem sweep_mono {F G : ℝ → ℝ} (R : Finset ℝ)
    (h : ∀ y, l < y → y ≤ t → F y ≤ G y) : sweep R l t F ≤ sweep R l t G := by
  exact sum_le_sum fun y hy =>
    mul_le_mul_of_nonneg_left (h y (mem_filter.mp hy).2.1 (mem_filter.mp hy).2.2)
      (levelGap_nonneg _ _)

private theorem sweep_weighted_drop (R : Finset ℝ) {F : ℝ → ℝ} {x b : ℝ}
    (hl : l ∈ R) (ht : t ∈ R) (hlt : l < t)
    (h : ∀ y, l < y → y ≤ t → (t - l) * (F y - x) ≤ b) :
    sweep R l t F - (t - l) * x ≤ b := by
  have hsum := sweep_mono (F := fun y => (t - l) * (F y - x)) (G := fun _ => b) R h
  have hid : sweep R l t (fun y => (t - l) * (F y - x)) =
      (t - l) * (sweep R l t F - sweep R l t (fun _ => x)) := by
    unfold sweep
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hid, sweep_const hl ht hlt.le, sweep_const hl ht hlt.le] at hsum
  exact le_of_mul_le_mul_left hsum (sub_pos.mpr hlt)

/-- The measured mass and actual residuals are both lower estimates of
their simultaneous integrals. The remaining correction is a boundary term. -/
theorem strip_integral (hf : IsSubmodular f) (he : f ∅ = 0) (hg : IsBase f g)
    (hq : lovasz f q = ∑ i, q i * g i) (hgrid : Grid R q φ)
    (hr : Run q φ a d c) (hs : Admissible R a d ε l t) (hε : 0 ≤ ε) :
    0 ≤ (t - l) * measured f q φ l t ∧
    (t - l) * measured f q φ l t ≤ sweep R l t (profile f q φ) ∧
    (t - l) * charge f g q φ l t ≤ sweep R l t (energy f g q φ) ∧
    sweep R l t (profile f q φ) - (t - l) * measured f q φ l t ≤
      ε * ((t - l) * charge f g q φ l t) +
        correction f g q φ a d ε l - correction f g q φ a d ε t := by
  refine ⟨mul_nonneg (sub_nonneg.mpr hs.lt.le) (gap_nonneg hf _ _), ?_, ?_, ?_⟩
  · rw [← sweep_const hs.left hs.right hs.lt.le]
    exact sweep_mono R fun _ hlo hhi =>
      sub_nonneg.mp (strip hf he hg hq hr hs.lo hlo hhi hs.hi).2.1
  · rw [← sweep_const hs.left hs.right hs.lt.le]
    exact sweep_mono R fun _ hlo hhi => (strip hf he hg hq hr hs.lo hlo hhi hs.hi).2.2.2
  · exact sweep_weighted_drop R hs.left hs.right hs.lt
      (fun _ hlo hhi => point_error hf he hg hq hgrid hr hs hε hlo hhi)

/-! ### Consecutive strips and runs -/

/-- The length-weighted sum of a two-threshold measurement. -/
def tally (S : List (ℝ × ℝ)) (F : ℝ → ℝ → ℝ) : ℝ :=
  (S.map fun p => (p.2 - p.1) * F p.1 p.2).sum

@[simp] theorem tally_nil (F : ℝ → ℝ → ℝ) : tally [] F = 0 := rfl

theorem tally_cons (S : List (ℝ × ℝ)) (F : ℝ → ℝ → ℝ) (l t : ℝ) :
    tally ((l,t) :: S) F = (t - l) * F l t + tally S F := by simp [tally]

theorem tally_append (S T : List (ℝ × ℝ)) (F : ℝ → ℝ → ℝ) :
    tally (S ++ T) F = tally S F + tally T F := by simp [tally]

@[simp] theorem sweep_self (R : Finset ℝ) (x : ℝ) (F : ℝ → ℝ) : sweep R x x F = 0 := by
  apply sum_eq_zero
  intro _ h
  exact False.elim ((mem_filter.mp h).2.1.not_ge (mem_filter.mp h).2.2)

/-- A contiguous list of admissible strips inside one run. The two indices
record the covered subinterval, so the partial sum retains its boundary terms. -/
inductive Strips (R : Finset ℝ) (a d ε : ℝ) : ℝ → ℝ → List (ℝ × ℝ) → Prop where
  | nil (x : ℝ) : Strips R a d ε x x []
  | cons {l t r : ℝ} {S : List (ℝ × ℝ)} (head : Admissible R a d ε l t)
    (tail : Strips R a d ε t r S) : Strips R a d ε l r ((l,t) :: S)

variable {S T : List (ℝ × ℝ)}

theorem Strips.le (h : Strips R a d ε l t S) : l ≤ t := by
  induction h with
  | nil => exact le_rfl
  | cons head _ ih => exact head.lt.le.trans ih

private theorem strip_sum (hf : IsSubmodular f) (he : f ∅ = 0) (hg : IsBase f g)
    (hq : lovasz f q = ∑ i, q i * g i) (hgrid : Grid R q φ) (hr : Run q φ a d c)
    (hε : 0 ≤ ε) (hs : Strips R a d ε l r S) :
    0 ≤ tally S (measured f q φ) ∧
    tally S (measured f q φ) ≤ sweep R l r (profile f q φ) ∧
    tally S (charge f g q φ) ≤ sweep R l r (energy f g q φ) ∧
    sweep R l r (profile f q φ) - tally S (measured f q φ) ≤
      ε * tally S (charge f g q φ) +
        correction f g q φ a d ε l - correction f g q φ a d ε r := by
  induction hs with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨h₀, h₁, h₂, h₃⟩ := strip_integral hf he hg hq hgrid hr head hε
    obtain ⟨h₄, h₅, h₆, h₇⟩ := ih
    rw [tally_cons, tally_cons, sweep_add R head.lt.le tail.le (profile f q φ),
      sweep_add R head.lt.le tail.le (energy f g q φ)]
    refine ⟨add_nonneg h₀ h₄, add_le_add h₁ h₅, add_le_add h₂ h₆, ?_⟩
    linarith only [h₃, h₇]

/-- Each run uses its own admissible subdivision. Consecutive runs need not
have the same number of strips or the same supporting breakpoints. -/
inductive Window (R : Finset ℝ) (q φ : α → ℝ) (c ε : ℝ) :
    ℝ → ℝ → List (ℝ × ℝ) → Prop where
  | run {a d : ℝ} {S : List (ℝ × ℝ)} (hr : Run q φ a d c)
    (hs : Strips R a d ε a d S) : Window R q φ c ε a d S
  | join {a b d : ℝ} {S T : List (ℝ × ℝ)} (hS : Window R q φ c ε a b S)
    (hT : Window R q φ c ε b d T) : Window R q φ c ε a d (S ++ T)

omit [DecidableEq α] [Fintype α] in
theorem Window.le (h : Window R q φ c ε a d S) : a ≤ d := by
  induction h with
  | run _ hs => exact hs.le
  | join _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The full rectification error is at most `ε` times the charge of the
actual endpoint masks. The bound holds for an arbitrary number of runs. -/
theorem window_estimates (hf : IsSubmodular f) (he : f ∅ = 0) (hg : IsBase f g)
    (hq : lovasz f q = ∑ i, q i * g i) (hgrid : Grid R q φ)
    (hε : 0 ≤ ε) (hw : Window R q φ c ε a d S) :
    0 ≤ tally S (measured f q φ) ∧
    tally S (measured f q φ) ≤ sweep R a d (profile f q φ) ∧
    tally S (charge f g q φ) ≤ sweep R a d (energy f g q φ) ∧
    sweep R a d (profile f q φ) - tally S (measured f q φ) ≤
      ε * tally S (charge f g q φ) := by
  induction hw with
  | @run a d S hr hs =>
    obtain ⟨h₀, h₁, h₂, h₃⟩ := strip_sum hf he hg hq hgrid hr hε hs
    have hlen := sub_nonneg.mpr hs.le
    have hl : correction f g q φ a d ε a ≤ 0 := by
      rw [correction, sub_self, zero_mul, zero_sub]
      exact mul_nonpos_of_nonneg_of_nonpos hε (neg_nonpos.mpr
        (mul_nonneg hlen (residual_nonneg hg _)))
    have hd : 0 ≤ correction f g q φ a d ε d := by
      rw [correction, sub_self, zero_mul, sub_zero]
      exact mul_nonneg hε (mul_nonneg hlen (residual_nonneg hg _))
    exact ⟨h₀, h₁, h₂, by linarith only [h₃, hl, hd]⟩
  | join hS hT ih₁ ih₂ =>
    obtain ⟨h₀, h₁, h₂, h₃⟩ := ih₁
    obtain ⟨h₄, h₅, h₆, h₇⟩ := ih₂
    rw [tally_append, tally_append, sweep_add R hS.le hT.le (profile f q φ),
      sweep_add R hS.le hT.le (energy f g q φ)]
    refine ⟨add_nonneg h₀ h₄, add_le_add h₁ h₅, add_le_add h₂ h₆, ?_⟩
    linarith only [h₃, h₇]

/-- The measured mass, the error and the charge of the actual masks at
any retained fold are controlled by the original width of this minor. -/
theorem sparse_window (hf : IsSubmodular f) (he : f ∅ = 0) (hg : IsBase f g)
    (hq : lovasz f q = ∑ i, q i * g i) (n : ℕ) (v φ : ℕ → α → ℝ)
    (hc : ∀ k ≤ n, Recenter (v k) (φ k)) (hn : ∀ k < n, v (k+1) = magnitude (φ k))
    (hgrid : Grid R q (φ n)) (hε : 0 ≤ ε) (hw : Window R q (φ n) c ε a d S) :
    let b := tally S (measured f q (φ n))
    let H := sweep R a d (profile f q (φ n))
    0 ≤ b ∧ 0 ≤ H - b ∧ H - b ≤ ε * centeredWidth f q (v 0) ∧
      tally S (charge f g q (φ n)) ≤ centeredWidth f q (v 0) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := window_estimates hf he hg hq hgrid hε hw
  obtain ⟨h₄, h₅⟩ := fold_local hf he hg hq n v φ hc hn hgrid a d
  have hcharge := h₂.trans (h₄.trans h₅)
  exact ⟨h₀, sub_nonneg.mpr h₁, h₃.trans (mul_le_mul_of_nonneg_left hcharge hε), hcharge⟩

end

end SFM.Folds
