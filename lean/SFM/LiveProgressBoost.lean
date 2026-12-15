module

public import SFM.LiveProgressAuxiliary
public import SFM.SparseGeometry

/-!
# One extra contracted support for the transport sampler

The auxiliary metric identifies the entire exterior of the selected
support, including the two fixed vertices. The original metric and this
one-support refinement are both dominated by the full payment metric.
The refinement changes no exterior-exterior distance.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Layers CenterUpdate
noncomputable section

variable {χ J : Type*}

namespace Boost
variable (G : Geometry χ J) (key : J) (p : χ → ℝ)

def M := Sparse.contract (G.outside key) (G.available key) G.raw

def plus (γ : ℝ) (i j : χ) := max (edge G.base p i j) (γ * M G key i j)

theorem M_pseudo : IsPseudometric (M G key) :=
  Sparse.contract_pseudo (G.available key) G.raw_pseudo

theorem pseudo {γ : ℝ} (hg : 0 ≤ γ) : IsPseudometric (plus G key p γ) := by
  have h := M_pseudo G key
  have hb := edge_pseudo G.base_pseudo p
  refine ⟨fun i => ?_, fun i j => ?_, fun i j k => ?_⟩
  · simp [plus, h.self, hb.self]
  · rw [plus, plus, h.symm i j, hb.symm i j]
  · unfold plus
    refine max_le ((hb.triangle i j k).trans (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
    refine (mul_le_mul_of_nonneg_left (h.triangle i j k) hg).trans ?_
    rw [mul_add]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)

theorem outside {i j : χ} (γ : ℝ) (hi : i ∈ G.outside key) (hj : j ∈ G.outside key) :
    plus G key p γ i j = edge G.base p i j := by
  rw [plus, M, Sparse.contract_zero (G.available key) G.raw_pseudo hi hj, mul_zero]
  exact max_eq_left ((edge_pseudo G.base_pseudo p).nonneg i j)

theorem between {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ G.factor key) (i j : χ) :
    γ * M G key i j ≤ G.piece p i j (some key) := by
  have hm (u v : χ) : γ * G.raw u v ≤ edge (G.scaled key) p u v :=
    (mul_le_mul_of_nonneg_right hγ' (G.raw_pseudo.nonneg u v)).trans
      (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (by norm_num)))
  have ht (u : χ) : γ * Sparse.depth (G.outside key) (G.available key) G.raw u ≤
      G.depth p key u := by
    refine le_inf' _ _ fun v hv => ?_
    exact (mul_le_mul_of_nonneg_left (inf'_le (G.raw u) hv) hγ).trans (hm u v)
  unfold M Sparse.contract
  change _ ≤ min (edge (G.scaled key) p i j) (G.depth p key i + G.depth p key j)
  unfold shortcut
  refine le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) hγ).trans (hm i j)) ?_
  apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hγ)
  rw [mul_add]
  exact add_le_add (ht i) (ht j)

variable [Fintype J]

theorem sandwich {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ G.factor key) (i j : χ) :
    edge G.base p i j ≤ plus G key p γ i j ∧ plus G key p γ i j ≤ G.metric p i j :=
  ⟨le_max_left _ _, max_le (G.base_le p i j)
    ((between G key p hγ hγ' i j).trans (G.piece_le p i j _))⟩

theorem small (s : Budget.Scale) (hb : s.p (-960000) ≤ G.factor key)
    {γ : ℝ} (hγ : γ ≤ s.p (-14911999)) (i j : χ) :
    γ * M G key i j ≤ s.p (-13951999) * G.metric p i j := by
  have h := (between G key p (s.nn _) hb i j).trans (G.piece_le p i j _)
  have ht := mul_le_mul_of_nonneg_left h (s.nn (-13951999))
  rw [← mul_assoc, s.mul] at ht
  exact (mul_le_mul_of_nonneg_right hγ ((M_pseudo G key).nonneg i j)).trans ht

theorem bounded {s : Budget.Scale} (hb : s.p (-960000) ≤ G.factor key)
    {γ : ℝ} (hγ : γ ≤ s.p (-14911999)) (i j : χ) :
    plus G key p γ i j ≤ G.metric p i j :=
  max_le (G.base_le p i j) ((small G key p s hb hγ i j).trans
    (mul_le_of_le_one_left ((G.pseudo p).nonneg i j)
      ((s.mono (by decide)).trans_eq s.pzero)))

end Boost
end
end SFM.LiveProgress
