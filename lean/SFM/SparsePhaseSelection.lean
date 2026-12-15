module
public import SFM.FiniteMenuTrialControl

/-!
# A single public minimum over all trials and stored phases

Every sampled point is repeated against each stored phase. The
selector sees only paid comparisons. Its analysis can use an
arbitrary successful stored phase, without that phase being identified
by observations or being common to different inputs.
-/

@[expose] public section
namespace SFM.Sparse.Phase
open Finset BaseField Kernels FiniteMenu FiniteMenu.Trial SlabSlack
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {X : Type*} {μ : Law X} {b : Form Q} {Z : X → Form Q}
  {G F : Finset (Form Q)} {C : Finset ℚ} {d r K v : ℕ} {h l : List Q}
  {P : Profile X} {D : PublicDraw (Fin r → X) K} {V : X → ℝ} {B c δ : ℝ} {x : Q → ℝ}

def index (i : Fin r) (j : Fin v) : Fin (r*v) := finProdFinEquiv (i,j)

def spread (v : ℕ) (t : Fin r → X) (i : Fin (r*v)) :=
  t (finProdFinEquiv.symm i).1

theorem project (t : Fin r → X) (i : Fin r) (j : Fin v) :
    spread v t (index i j) = t i := by
  rw [spread,index,Equiv.symm_apply_apply]

theorem choose (S : Setup μ b Z G F C d h) (hδ : 0 < δ)
    (hp : Represents μ b Z x (rescale P hδ)) (hd : P.Covers d)
    (hq : Quality D P d V B) (i : Fin K)
    (hf : P.failed d V B (D.codes.decode i) = 0)
    (hc : 0 ≤ c) (hl : h ⊆ l) (p : Scores F C (r*v))
    (paid : ∀ j, (S.inspect (spread v (D.codes.decode i) j) (observe G x h)).1 = true →
      (p.M j).Supported l ∧ (p.L j).Supported l)
    (j₀ : Fin v)
    (cal : ∀ j, (S.inspect (D.codes.decode i j) (observe G x h)).1 = true →
      (p.M (index j j₀)).eval x + (p.L (index j j₀)).eval x / (p.a (index j j₀) : ℝ)
        ≤ c * V (D.codes.decode i j)) :
    let t := spread v (D.codes.decode i)
    ∃ j, S.pick t l p (observe G x l) = some j ∧ P.accept (t j) ∧
      calibrated P t d p.M p.L p.a x j ≤ c * (2 * B) ∧
      P.b / 2 ≤ 2 * P.h * P.p d (t j) * P.H (t j) ∧
      2 * P.h * P.p d (t j) * P.H (t j) ≤ P.b := by
  let t := spread v (D.codes.decode i)
  have ht (j) : D.codes.decode i j ∈ μ.support := by
    rw [← hp.law]
    exact Fintype.mem_piFinset.mp (hq.support i) j
  have ht' (j) : t j ∈ μ.support := ht _
  obtain ⟨j,hj,hcost⟩ := good_of_success hf
  have hpick := S.pick_eq hδ hp ht' hl p paid
  have hgood : P.accept (t (index j j₀)) := by rwa [show t _ = _ from project _ _ _]
  obtain ⟨b',hb,ha,hle⟩ := selected (ok := fun u => P.accept (t u))
    (calibrated P t d p.M p.L p.a x) ⟨index j j₀,hgood⟩
  have hsup : t b' ∈ P.μ.support := by rw [show P.μ = μ from hp.law]; exact ht' _
  refine ⟨b',hpick.trans hb,ha,(hle _ hgood).trans ?_,P.rounded hd hsup ha⟩
  rw [calibrated,show t _ = _ from project _ _ _]
  have hz := mul_le_mul_of_nonneg_left
    (cal j ((S.inspect_eq hδ hp (ht j)).1.mpr hj)) (P.p_pos d (D.codes.decode i j)).le
  rw [mul_left_comm _ c] at hz
  exact hz.trans (mul_le_mul_of_nonneg_left hcost hc)

end
end SFM.Sparse.Phase
