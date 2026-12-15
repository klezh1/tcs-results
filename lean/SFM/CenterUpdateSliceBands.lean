module

public import SFM.FiniteMenuShortest
public import SFM.SparseRowMasks

/-!
# Canonical strips and both shores on equivalent enlarged windows

The choice of a shortest valid subdivision depends only on the local
list of angular values and signed phases. Matching those numbers is
sufficient even if the rest of the two layouts have different sizes.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset Folds Widths
open scoped Classical
noncomputable section

variable {ι κ : Type} {q : ι → ℝ} {r : κ → ℝ}
    {φ : ℕ → ι → ℝ} {ψ : ℕ → κ → ℝ} {K K' m k : ℕ}
    {R R' : ℕ → ℝ} {h h' : ℕ → ℕ} {ζ δ : ℝ} {D : Finset ι} {D' : Finset κ}
    (P : Plan q φ K m h R ζ D δ k) (Q : Plan r ψ K' m h' R' ζ D' δ k)
    (i : Families K) (j : Families K') (u : Rows m)
    (e : Region (R i.1) i.2 u q ≃ Region (R' j.1) j.2 u r)
    (hR : R i.1 = R' j.1) (hh : h i.1 = h' j.1) (hp : i.2 = j.2)
    (hq : ∀ x : Region (R i.1) i.2 u q, q x.val = r (e x).val)
    (hφ : ∀ x : Region (R i.1) i.2 u q, φ i.1 x.val = ψ j.1 (e x).val)

include hR hp hq hφ in
private theorem replace_local :
    ∀ x, (∃ y, q x = r y ∧ φ i.1 x = ψ j.1 y) ∨
      q x + R' j.1 / 4 ≤ lo (R' j.1) j.2 u ∨ hi (R' j.1) j.2 u ≤ q x - R' j.1 / 4 := by
  intro x
  rw [← hR,← hp]
  by_cases hx : BaseField.Windows.inside (R i.1) (number i.2 u) (q x)
  · exact .inl ⟨_,hq ⟨x,hx⟩,hφ ⟨x,hx⟩⟩
  rw [BaseField.Windows.inside,start,stop_eq,not_and_or] at hx
  exact .inr (hx.imp (fun ht => by linarith only [ht]) (fun ht => by linarith only [ht]))

include hR hh hp hq hφ in
theorem local_strips : P.canonical.strips i u = Q.canonical.strips j u := by
  apply congrArg shortest
  funext S
  have hb := (P.deck.bands _ i.1.isLt).bound
  have hb' := (Q.deck.bands _ j.1.isLt).bound
  apply propext
  constructor
  · intro hw
    have hs := replace_local (φ := ψ) (ψ := φ) j i u e.symm hR.symm hp.symm
      (fun x => by rw [hq,e.apply_symm_apply]) (fun x => by rw [hφ,e.apply_symm_apply])
    rw [← hR,← hh,← hp]
    rw [← hR] at hb'
    exact move hw hb' hs
  · intro hw
    rw [hR,hh,hp]
    rw [hR] at hb
    exact move hw hb (replace_local i j u e hR hp hq hφ)

variable [Fintype ι] [Fintype κ]

include hq hφ in
theorem local_masks (x : P.Ticket i u) (y : Q.Ticket j u)
    (ht : (P.strips i u).get x = (Q.strips j u).get y)
    (v : Region (R i.1) i.2 u q) :
    (v ∈ P.negativeMask i u x ↔ e v ∈ Q.negativeMask j u y) ∧
    (v ∈ P.positiveMask i u x ↔ e v ∈ Q.positiveMask j u y) := by
  simp only [negativeMask,positiveMask,mem_above,mem_upperSet,Pi.sub_apply,Pi.add_apply,
    Function.comp_apply,ht]
  change (_ < q v.val - φ i.1 v.val ↔ _ < r (e v).val - ψ j.1 (e v).val) ∧
    (_ ≤ q v.val + φ i.1 v.val ↔ _ ≤ r (e v).val + ψ j.1 (e v).val)
  rw [hq v,hφ v]
  simp

end
end SFM.Sparse.Parity.Plan
