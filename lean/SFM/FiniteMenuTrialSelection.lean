module

public import SFM.FiniteMenuPrimaryQuality

/-!
# Reading the winner after the pilots

Only scores of accepted pieces are required to have been measured.
The reference profile may be expressed in different length units from
the measured affine forms. The score is the unscaled calibrated quantity
multiplied by the common dyadic choice.
-/

@[expose] public section
namespace SFM.FiniteMenu.Trial

open Finset Kernels SlabSlack BaseField
open scoped Classical
noncomputable section

variable {X : Type*} {Q : Type} [Fintype Q] {r d K : ℕ}
  {F G : Finset (Form Q)} {C : Finset ℚ} {b : Form Q} {Z : X → Form Q}
  {h : List Q} {x : Q → ℝ} {μ : SlabSlack.Law X} {P : Profile X} {δ : ℝ}
  {M L : Fin r → Form Q} {a : Fin r → ℚ}

def calibrated (P : Profile X) (t : Fin r → X) (d : ℕ)
    (M L : Fin r → Form Q) (a : Fin r → ℚ) (x : Q → ℝ) (i : Fin r) :=
  P.p d (t i) * ((M i).eval x + (L i).eval x / (a i : ℝ))

theorem acceptance_eq (hδ : 0 < δ) (hp : Represents μ b Z x (rescale P hδ))
    {t : X} (ht : t ∈ μ.support) :
    (b.eval x ≤ (Z t).eval x ↔ P.accept t) := by
  rw [hp.mass, hp.twice t ht]
  exact rescale_accept P hδ t

theorem choice_eq (hδ : 0 < δ) (hp : Represents μ b Z x (rescale P hδ))
    {t : Fin r → X} (ht : ∀ i, t i ∈ μ.support) (d : ℕ)
    (M L : Fin r → Form Q) (a : Fin r → ℚ) :
    choice d b (Z ∘ t) M L a x =
      BaseField.select (fun i => P.accept (t i)) (calibrated P t d M L a x) := by
  apply BaseField.select_congr (fun i => acceptance_eq hδ hp (ht i))
  have e (i) : BaseField.activation d (b.eval x) ((Z ∘ t) i |>.eval x) = P.p d (t i) := by
    rw [Function.comp_apply, hp.mass, hp.twice _ (ht i)]
    exact rescale_activation P hδ d (t i)
  intro i j _ _
  rw [e i, e j]
  rfl

/-- A fixed post-pilot decoder. It receives the publicly sampled points
and uses only the affine forms available after those pilots. -/
theorem read_calibrated (hg : menuForms F C d ⊆ G) (hb : b ∈ F)
    (hz : ∀ t ∈ μ.support, Z t ∈ F) (sb : b.Supported h)
    (sz : ∀ t ∈ μ.support, (Z t).Supported h)
    {t : Fin r → X} (ht : ∀ i, t i ∈ μ.support)
    (hm : ∀ i, M i ∈ F) (hl : ∀ i, L i ∈ F) (ha : ∀ i, a i ∈ C) :
    ∃ read : Menu.Signs ↥G → Option (Fin r),
      ∀ (x : Q → ℝ) (P : Profile X) (δ : ℝ) (hδ : 0 < δ),
        Represents μ b Z x (rescale P hδ) →
        (∀ i, P.accept (t i) → (M i).Supported h ∧ (L i).Supported h) →
        read (observe G x h) =
          BaseField.select (fun i => P.accept (t i)) (calibrated P t d M L a x) := by
  obtain ⟨read,hr⟩ := read_selection (Z := Z ∘ t) hg hb
    (fun i => hz _ (ht i)) hm hl ha sb (fun i => sz _ (ht i))
  refine ⟨read, fun x P δ hδ hp paid => ?_⟩
  rw [← choice_eq hδ hp ht d M L a]
  exact hr x (fun i hi => paid i ((acceptance_eq hδ hp (ht i)).mp hi))

variable {D : PublicDraw (Fin r → X) K} {V : X → ℝ} {B c : ℝ}

theorem Quality.selected (hq : Quality D P d V B) (hd : P.Covers d) (i : Fin K)
    (hf : P.failed d V B (D.codes.decode i) = 0) (hc : 0 ≤ c)
    (score : Fin r → ℝ) (cal : ∀ j, P.accept (D.codes.decode i j) →
      score j ≤ c * (P.p d (D.codes.decode i j) * V (D.codes.decode i j))) :
    let t := D.codes.decode i
    ∃ j, BaseField.select (fun j => P.accept (t j)) score = some j ∧
      P.accept (t j) ∧ score j ≤ c * (2 * B) ∧
      P.b / 2 ≤ 2 * P.h * P.p d (t j) * P.H (t j) ∧
      2 * P.h * P.p d (t j) * P.H (t j) ≤ P.b :=
  P.selected_trial (hq.support i) hd (good_of_success hf) score hc cal

/-- The pilots need only bound the unactivated quantity. Positivity of
the activation is proved before multiplying either side of the inequality. -/
theorem Quality.measured (hq : Quality D P d V B) (hd : P.Covers d) (i : Fin K)
    (hf : P.failed d V B (D.codes.decode i) = 0) (hc : 0 ≤ c)
    (cal : ∀ j, P.accept (D.codes.decode i j) →
      (M j).eval x + (L j).eval x / (a j : ℝ) ≤ c * V (D.codes.decode i j))
    {out : Option (Fin r)}
    (hout : out = BaseField.select (fun j => P.accept (D.codes.decode i j))
      (calibrated P (D.codes.decode i) d M L a x)) :
    let t := D.codes.decode i
    ∃ j, out = some j ∧ P.accept (t j) ∧
      calibrated P t d M L a x j ≤ c * (2 * B) ∧
      P.b / 2 ≤ 2 * P.h * P.p d (t j) * P.H (t j) ∧
      2 * P.h * P.p d (t j) * P.H (t j) ≤ P.b := by
  rw [hout]
  apply hq.selected hd i hf hc
  intro j hj
  rw [calibrated, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (cal j hj) (P.p_pos d _).le

end
end SFM.FiniteMenu.Trial
