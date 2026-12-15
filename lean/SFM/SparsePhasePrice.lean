module
public import SFM.SparseRepeated

/-!
# Price guarantee for the public trial minimum

The scores in the menu are ordered by the product of the fresh
trial number and the stored phase number. The minimizing index is
common to all inputs with the same observations.
-/

@[expose] public section
namespace SFM.Sparse.Phase
open Finset BaseField Kernels FiniteMenu FiniteMenu.Trial SlabSlack
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] {X : Type*} {μ : Law X} {b : Form Q} {Z : X → Form Q}
  {G F : Finset (Form Q)} {C : Finset ℚ} {d r K v : ℕ} {h l : List Q}
  {P : Profile X} {D : PublicDraw (Fin r → X) K} {V : Fin v → X → ℝ} {B c δ : ℝ}
  {x : Q → ℝ}

theorem choose_price (S : Setup μ b Z G F C d h) (hδ : 0 < δ)
    (hp : Represents μ b Z x (rescale P hδ)) (hd : P.Covers d)
    (i : Fin K) (hit : Hit D P V B d i)
    (hc : 0 ≤ c) (hl : h ⊆ l) (p : Scores F C (r*v))
    (W : Fin r → Fin v → ℝ)
    (paid : ∀ j, (S.inspect (D.codes.decode i j) (observe G x h)).1 = true →
      ∀ k : Fin v, let a := index j k
      (p.M a).Supported l ∧ (p.L a).Supported l ∧
      (p.M a).eval x + (p.L a).eval x / (p.a a : ℝ) = W j k)
    (cal : ∀ j, (S.inspect (D.codes.decode i j) (observe G x h)).1 = true →
      ∀ k : Fin v, W j k ≤ c * V k (D.codes.decode i j)) :
    ∃ j k, S.pick (spread v (D.codes.decode i)) l p (observe G x l) = some (index j k) ∧
      P.accept (D.codes.decode i j) ∧ P.p d (D.codes.decode i j) * W j k ≤ c * (2*B) := by
  obtain ⟨e,hq,hf⟩ := hit
  have a (z : Fin (r*v)) (hz :
      (S.inspect (spread v (D.codes.decode i) z) (observe G x h)).1 = true) :
      (p.M z).Supported l ∧ (p.L z).Supported l := by
    obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective z
    rw [show spread v (D.codes.decode i) (finProdFinEquiv (j,k)) = D.codes.decode i j from
      project _ j k] at hz
    exact ⟨(paid j hz k).1,(paid j hz k).2.1⟩
  obtain ⟨z,zp,za,zc,_⟩ := choose S hδ hp hd hq i hf hc hl p a e
    (fun j hj => (paid j hj e).2.2.le.trans (cal j hj e))
  obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective z
  have hz : spread v (D.codes.decode i) (finProdFinEquiv (j,k)) = D.codes.decode i j :=
    project _ _ _
  rw [hz] at za
  have hmem := Fintype.mem_piFinset.mp (hq.support i) j
  change D.codes.decode i j ∈ P.μ.support at hmem
  rw [show P.μ = μ from hp.law] at hmem
  have ha := (S.inspect_eq hδ hp hmem).1.mpr za
  refine ⟨j,k,zp,za,?_⟩
  rw [calibrated,hz] at zc
  rw [← (paid j ha k).2.2]
  exact zc

end
end SFM.Sparse.Phase

