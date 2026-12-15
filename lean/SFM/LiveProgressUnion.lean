module

public import SFM.LiveProgressEmbedding
public import SFM.SparseAssembly

/-!
# A single list for the full payment metric

An embedding of the quotient combines the primary list and every
support's field list. The displacement slope leaves a factor of 32 for
the boundary-clearance constants in the reserve proof.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset
noncomputable section

namespace Embedding
variable {ι F : Type*} [Fintype ι] [Fintype F] [Nonempty F]
  {metric : ι → ι → ℝ} {C : ℝ}

def of_margin (s : Budget.Scale) (w : F → ι → ℝ) (hc : 1 ≤ C)
    (hw : ∀ i j, ∃ k, metric i j ≤ C * |w k i - w k j|)
    (hf : factor ι F C ≤ s.p 1 / 32) : Embedding metric F (32 * s.p (-1)) :=
  of_witness w hc hw (mul_nonneg (by norm_num) (s.nn _)) (by
    rw [← mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by norm_num : (0 : ℝ) < 32)).mp hf)
      (s.nn (-1)))
    rw [s.mul]
    exact s.pzero.le)

open Sparse CenterUpdate
variable {χ γ Z : Type*} [Fintype χ] [Fintype γ] [Fintype Z] [Nonempty Z]
  {G : Geometry χ γ} {s : Budget.Scale} {p : χ → ℝ} {lift : ι ↪ χ} {w : ι → ℝ}
  {n : ℕ} {a ζ : ℝ} {ε b : γ → ℝ} {d : γ → ℕ} {v : γ → Data χ n}
  {z : Z → ι → ℝ}

def union (h : Reset s G p lift w)
    (H : ∀ u, Series s (G.outside u) (G.available u) (edge (G.scaled u) p)
      (G.factor u) a (ε u) ζ (b u) (d u) (v u))
    (ha : 0 < a) (ha' : a ≤ 1)
    (hz : ∀ i j, ∃ k, edge G.base p (lift i) (lift j) ≤ 4 * |z k i - z k j|)
    (hf : factor ι (Combined Z γ n (Fintype.card χ))
      (Sparse.distortion (Fintype.card χ) a) ≤ s.p 1 / 32) :
    Embedding (fun i j => G.metric p (lift i) (lift j)) (Combined Z γ n (Fintype.card χ))
      (32 * s.p (-1)) :=
  of_margin s (combined G lift z a ε ζ d v)
    ((by norm_num : (1 : ℝ) ≤ 8).trans (Sparse.distortion_ge _ ha ha'))
    (Sparse.separates h H ha ha' hz) hf

end Embedding
end
end SFM.LiveProgress
