module

public import SFM.CenterUpdateOrdinary

/-!
# Installing a center and reusing it at later visits

The coefficients and disagreement matrix are frozen using a selected
member of each retained equality class. The ordinary test at the
current visit uses the current supports. No comparison between the
old and new exteriors of a small support is required.
-/

@[expose] public section
namespace SFM.CenterUpdate
open Finset Budget
open scoped Classical
noncomputable section

variable {α ι Ω Ω' Ω'' : Type*} [Fintype ι] [Fintype Ω] [Fintype Ω'] [Fintype Ω'']
    {s : Scale} {u : Visit α Ω} {w : Visit α Ω'} {v : Visit α Ω''}

theorem reject_small (s : Scale) : s.p (-31360000) ≤ s.p (-960000) := s.mono (by decide)

theorem b_tiny (s : Scale) : 256 * s.p (-960000) ≤ s.p (-4) := by
  linarith only [s.step_le (show (-960000 : ℤ) < -5 by decide),
    s.step_le (show (-5 : ℤ) < -4 by decide), s.nn (-960000)]

theorem b_small (s : Scale) : s.p (-960000) ≤ 1/100 := by
  linarith only [b_tiny s, s.small (show (-4 : ℤ) < 0 by decide)]

theorem xi_small (s : Scale) : s.p (-4) ≤ 1/10 := by
  linarith only [s.small (show (-4 : ℤ) < 0 by decide)]

/-- An explicit admissible envelope for all ladder losses, provided
the ladder height and the bundle comparison are bounded together by
the indicated subpower factor. -/
def Ladder.factor (L : Ladder α) (K : ℝ) :=
  4 * (2 + (L.last : ℝ) * (3 * (4 + 2 * K))) * 16

theorem Ladder.loss_bound (L : Ladder α) {K : ℝ} (h : L.factor K ≤ s.p 1) :
    4 * L.loss (16 * s.p (-4)) K ≤ s.p (-3) := by
  have hh := mul_le_mul_of_nonneg_right h (s.nn (-4))
  rw [s.mul] at hh
  change L.factor K * s.p (-4) ≤ s.p (-3) at hh
  unfold factor at hh
  unfold loss
  linarith only [hh]

/-- Shrinking the admissible coefficient by a constant still allows
the fixed-bit tests and the ordinary extensions, for sufficiently
large n. The two numerical hypotheses are subpower bounds. -/
theorem Ladder.slack (L : Ladder α) {K : ℝ} (hK : 0 ≤ K) (h : 16 * L.factor K ≤ s.p 1) :
    4 * L.loss (16 * s.p (-4)) K ≤ s.p (-3) / 16 ∧
    32 * s.p (-4) ≤ s.p (-3) / 16 ∧ s.p (-3) / 16 ≤ 1/16 := by
  have hh := mul_le_mul_of_nonneg_right h (s.nn (-4))
  rw [s.mul] at hh
  change 16 * L.factor K * s.p (-4) ≤ s.p (-3) at hh
  have hh' : 32 ≤ L.factor K := by
    unfold factor
    linarith only [show 0 ≤ (L.last : ℝ) * (3 * (4 + 2 * K)) by positivity]
  refine ⟨?_, ?_, ?_⟩
  · unfold factor at hh
    unfold loss
    linarith only [hh]
  · linarith only [hh, mul_le_mul_of_nonneg_right hh' (s.nn (-4))]
  · linarith only [s.small (show (-3 : ℤ) < 0 by decide)]

/-- The ordinary and rejection checks specific to one visit.
The statements about the residual or the updated center are conclusions. -/
structure Ready (A : Coefficients s u) (v : Visit α Ω'') (S : Supports α ι) (ε : ℝ) where
  ladder : Ladder α
  K : ℝ
  K_nn : 0 ≤ K
  start : ladder.r 0 ≤ s.p (-16000256)
  quiet : ladder.Quiet A (fun i => v.p i - u.p i) (16 * s.p (-4))
  covered : ladder.Covered A S K
  loss : 4 * ladder.loss (16 * s.p (-4)) K ≤ ε
  fresh : u.Fresh v (s.p (-4))
  reject : 1 - v.z ≤ s.p (-31360000)

namespace Ready

variable [Fintype α] {A : Coefficients s u} {S T : Supports α ι}
    {ε : ℝ} (priority : α → ℕ) (Z : Finset α)

theorem drift (hw : u.Fresh w (s.p (-4))) (hr : 1 - w.z ≤ s.p (-31360000))
    (h : Ready A v T ε) (hε : ε ≤ 1/16) :
    (v.snapshot u Z h.reject).DriftBound (A.frozen w priority T) ε := by
  have h₀ : 0 ≤ h.ladder.loss (16 * s.p (-4)) h.K := by
    have h₁ := h.K_nn
    have h₂ := s.nn (-4)
    unfold Ladder.loss
    positivity
  refine Snapshot.drift_of_birth _ (A.old T) _ _ (C := 2) h₀ ?_ (by norm_num) ?_
    (fun _ => Subset.rfl) ?_ (u.birth_raw w hw (xi_small s) hr) rfl T.hi
    (h.ladder.age A _ _ T h.K (mul_nonneg (by norm_num) (s.nn _)) h.quiet h.start h.covered)
  · linarith only [h.loss, hε]
  · linarith only [h.loss]
  · intro i j
    refine (A.compare w priority T hw (xi_small s) hr i j).1.trans (add_le_add le_rfl ?_)
    change _ ≤ 8 * (2 * s.p (-31360000))
    linarith only [mul_le_mul_of_nonneg_right
        (s.small (show (-256 : ℤ) < 0 by decide)) (s.nn (-31360000)), s.nn (-31360000)]

theorem separate (h : Ready A v T ε) (w : Visit α Ω') (he : s.p (-4) ≤ ε) :
    (v.snapshot u Z h.reject).Separation (A.frozen w priority T)
      ε (s.p (-960000)) (s.p (-30432000)) :=
  separation s (fun i => A.nn (w.rep priority i)) w.raw_pseudo w.raw_le T _ le_rfl he

/-- A single position vector is determined by the reset data. -/
theorem install [Nonempty α] {lo hi : α} (hu : u.Ends lo hi) (hw : w.Ends lo hi)
    (hl : lo ∉ Z) (hh : hi ∉ Z) (h : Ready A w S ε)
    (hm : u.Off w Z (s.p (-960000))) (he : 32 * s.p (-4) ≤ ε) (he' : ε ≤ 1/16) :
    let P := w.snapshot u Z h.reject
    let G := A.frozen w priority S
    ∃ c, P.Correct G ε c ∧ P.step G ε c = c ∧ ∀ y, P.step G ε y = y → y = c := by
  have hn : s.p (-4) ≤ ε := by linarith only [he, s.nn (-4)]
  refine Snapshot.reset _ _ _ (s.p (-960000)) (s.p (-30432000))
    ((s.nn _).trans hn) (by linarith only [he']) (h.drift priority Z h.fresh h.reject he')
    (u.endpoints w Z hu hw hl hh h.fresh (xi_small s) h.reject (reject_small s) hm he
      ((b_tiny s).trans hn)) ?_ (h.separate priority Z w hn)
  exact u.contrast_reset w Z rfl h.fresh (xi_small s) h.reject (reject_small s) (b_small s) hm

/-- The original center and the retained equality classes persist
through an arbitrary number of changes to the low supports. -/
theorem retain {lo hi : α} (hw : w.Ends lo hi) (hv : v.Ends lo hi)
    (h : Ready A w S ε) (h' : Ready A v T ε) (hs : w.Stored v (s.p (-960000)))
    (hf : S.r = T.r) (ho : ∀ k, s.p (-960000) < S.r k → S.exterior k = T.exterior k)
    (he : s.p (-4) ≤ ε) (he' : ε ≤ 1/16)
    {c : α → ℝ} (hc : (w.snapshot u Z h.reject).Correct (A.frozen w priority S) ε c) :
    (v.snapshot u Z h'.reject).Correct (A.frozen w priority T) (2*ε) c ∧
    (∀ i j, v.raw i j = 0 ↔ w.raw i j = 0) ∧
    (∀ i j, v.raw i j = 0 → c i = c j) ∧
    (∀ i, v.q i = 0 ∨ v.q i = 1 → c i = v.q i) := by
  have hn := (s.nn _).trans he
  have ha : Continues (A.frozen w priority S) (A.frozen w priority T) (s.p (-960000)) :=
    ⟨rfl, rfl, hf, ho⟩
  have hl := u.keep w v Z _ _ hw hv h.reject h'.reject (reject_small s) hn
    (by linarith only [he']) ((b_tiny s).trans he) hs rfl ha (h'.separate priority Z w he)
    (h'.drift priority Z h.fresh h.reject he') hc
  have hz := w.stored_zero v (h.reject.trans (reject_small s)) (h'.reject.trans (reject_small s))
    (b_small s) hs
  have he₂ : 2 * ε < 16 := by linarith only [he']
  have he₁ : 0 ≤ 2 * ε := by positivity
  refine ⟨hl, hz, ?_, hl.pinned he₁ he₂⟩
  intro i j hij
  have hp := v.q_gap i j
  rw [hij, abs_nonpos_iff, sub_eq_zero] at hp
  exact hl.identified he₁ he₂ hp (A.equal_base w priority T ((hz i j).mp hij)) ((hz i j).mp hij)

end Ready
end
end SFM.CenterUpdate
