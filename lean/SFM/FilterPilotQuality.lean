module
public import SFM.FilterPilotRegion
public import SFM.FiniteMenuPrimaryQuality

/-!
# The coded trial guarantee with actual local masks

A successful trial word is a property of the coded threshold and
phase list alone. The proof uses the global draw read by the public
controller and the local grid bill at the same pair of coordinates.
-/

@[expose] public section
namespace SFM.FilterPilot
open Finset BaseField BaseField.Windows Widths Folds SignBase FiniteMenu
noncomputable section

variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V]
    {f : Finset α → ℝ} {q : α → ℝ} {R : Finset ℝ}
    {a δ u h : ℝ} {m N d r K b : ℕ} {j : ℤ}
    {μ : V → V → ℝ} {A ζ ε : ℝ}
    (S : Bank μ A ζ d) (e : α → V) (q₀ : V → ℝ)
    (v : Direction (Fintype.card V) d)

theorem quality (hε : 0 ≤ ε) (hε' : ε < 1) (hζ : 0 < ζ)
    (B : Sparse.Batch m N a δ u q (fun k => primaryMap S ε q₀ k ∘ e))
    (hf : IsSubmodular f) (hh : h = height ζ v)
    {g : Region h j q → ℝ} (hg : IsBase (localTable h j q f) g)
    (hq : lovasz (localTable h j q f) (q ∘ labels h j q) =
      ∑ i, (q ∘ labels h j q) i * g i)
    (hgrid : Grid R q (pull S ε e v)) (hl : lo h j ∈ R) (ht : hi h j ∈ R)
    (hlt : lo h j < hi h j) (hp : 0 < sweep R (lo h j) (hi h j) (profile f q (pull S ε e v)))
    (D : PublicDraw (Fin r → ℝ × Fin m) K)
    (hd : (primary hf q (pull S ε e v) hl ht hlt B.phases hp).Covers b)
    (hD : D.abstractLaw = trials ((primary hf q (pull S ε e v) hl ht hlt B.phases hp).publicDraw hd) r) :
    let z := fun k => primaryMap S ε q₀ k ∘ e
    Trial.Quality D (primary hf q (pull S ε e v) hl ht hlt B.phases hp) b
      (charge h j q f g (pull S ε e v) z N a δ u) (4 * budget h j q f z) := by
  obtain ⟨hi',hm⟩ := region S e q₀ v hε hε' hζ B hf hh hg hq hgrid hl ht hlt
  exact Trial.quality_of_law D hd hD (mul_pos (by norm_num) (hp.trans_le hi'))
    (fun x _ => charge_nn B hf (hh.symm ▸ (height_pos hζ v).le) hg _ x) hm

end
end SFM.FilterPilot
