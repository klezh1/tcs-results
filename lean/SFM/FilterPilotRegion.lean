module
public import SFM.FilterPilotEnergy
public import SFM.BaseFieldParities
public import SFM.BaseFieldPullback

/-!
# Charging the public profile to the local pilot

The public comparison law reads the unrestricted table. Its charge
uses only the normalized minor on the enlarged cell. Restricting the
fold commutes with pulling it back from the original bank, and the
integrated local profile is exactly the public one.
-/

@[expose] public section
namespace SFM.FilterPilot
open Finset BaseField BaseField.Windows Widths Folds SignBase
noncomputable section

variable {α Z : Type} [Fintype α] [DecidableEq α] [Fintype Z]
    {f : Finset α → ℝ} {q : α → ℝ} {R : Finset ℝ}
    {a δ u h : ℝ} {m N : ℕ} {z : Z → α → ℝ} {j : ℤ}

def localTable (h : ℝ) (j : ℤ) (q : α → ℝ) (f : Finset α → ℝ) :=
  minor (labels h j q) f (preceding h j q)

def budget (h : ℝ) (j : ℤ) (q : α → ℝ) (f : Finset α → ℝ) (z : Z → α → ℝ) :=
  ∑ k, centeredWidth (localTable h j q f) (q ∘ labels h j q) (z k ∘ labels h j q)

def charge (h : ℝ) (j : ℤ) (q : α → ℝ) (f : Finset α → ℝ)
    (g : Region h j q → ℝ) (φ : α → ℝ) (z : Z → α → ℝ) (N : ℕ) (a δ u : ℝ) :
    (ℝ × Fin m) → ℝ :=
  value (localTable h j q f) g (q ∘ labels h j q) (φ ∘ labels h j q)
    (fun k => z k ∘ labels h j q) N a δ u h (budget h j q f z)

theorem budget_nn (hf : IsSubmodular f) (h : ℝ) (j : ℤ) (q : α → ℝ)
    (z : Z → α → ℝ) : 0 ≤ budget h j q f z :=
  sum_nonneg fun _ _ => Lovasz.width_nonneg (minor_submodular _ hf _)
    (minor_empty _ _ _) _ _

theorem total {W : Type} [Fintype W] {index : W → ℤ} (hp : Parity index) (hh : 0 < h)
    (hf : IsSubmodular f) (he : f ∅ = 0) (q : α → ℝ) (z : Z → α → ℝ) :
    (∑ i, budget h (index i) q f z) ≤ ∑ k, centeredWidth f q (z k) :=
  hp.widths hh hf he q z

theorem charge_nn (B : Sparse.Batch m N a δ u q z) (hf : IsSubmodular f)
    (hh : 0 ≤ h) {g : Region h j q → ℝ} (hg : IsBase (localTable h j q f) g)
    (φ : α → ℝ) (x : ℝ × Fin m) : 0 ≤ charge h j q f g φ z N a δ u x :=
  nonneg (B.restrict (labels h j q)) (minor_submodular _ hf _) hg hh
    (budget_nn hf h j q z) _ x

variable {V : Type} [Fintype V] {μ : V → V → ℝ} {A ζ ε : ℝ} {d : ℕ}
    (S : Bank μ A ζ d) (e : α → V) (q₀ : V → ℝ)
    (v : Direction (Fintype.card V) d)

theorem region (hε : 0 ≤ ε) (hε' : ε < 1) (hζ : 0 < ζ)
    (B : Sparse.Batch m N a δ u q (fun k => primaryMap S ε q₀ k ∘ e))
    (hf : IsSubmodular f) (hh : h = height ζ v)
    {g : Region h j q → ℝ} (hg : IsBase (localTable h j q f) g)
    (hq : lovasz (localTable h j q f) (q ∘ labels h j q) =
      ∑ i, (q ∘ labels h j q) i * g i)
    (hgrid : Grid R q (pull S ε e v)) (hl : lo h j ∈ R) (ht : hi h j ∈ R)
    (hlt : lo h j < hi h j) :
    let z := fun k => primaryMap S ε q₀ k ∘ e
    sweep R (lo h j) (hi h j) (profile f q (pull S ε e v)) ≤ budget h j q f z ∧
      (joint (thresholdLaw hl ht hlt) (shifts B.phases)).mean
        (charge h j q f g (pull S ε e v) z N a δ u) ≤ 4 * budget h j q f z := by
  subst h
  let h := height ζ v
  let l := labels h j q
  have G : Grid R (q ∘ l) (pull S ε e v ∘ l) :=
    ⟨hgrid.nonempty,fun i => hgrid.plus (l i),fun i => hgrid.minus (l i)⟩
  have hh' : hi h j - lo h j = h := by rw [hi,lo];ring
  have hm := ramp (v := (S v.1).raw v.2.1 ∘ e ∘ l) (B.restrict l)
    (minor_submodular _ hf _) (minor_empty _ _ _) hg hq hε hε' hζ
    (fun i => (S v.1).raw_range (span_pos hζ _).le v.2.1 (e (l i)))
    (Nat.le_of_lt_succ v.2.2.isLt) G hl ht hlt (some (v.1,v.2.1)) rfl
  rw [hh'] at hm
  exact ⟨(restricted_sweep (pull_bound S e hε hε' hζ v) j f q R).symm.le.trans hm.1,hm.2⟩

end
end SFM.FilterPilot
