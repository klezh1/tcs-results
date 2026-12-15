module

public import SFM.LiveProgressCalibration
public import SFM.LiveProgressUnion
public import SFM.SparseProfile

/-!
# The full list of sparse strip integrals

All centering and fold errors in the profile are discharged separately
for each live coordinate using the primary witnesses. The physical
widths are evaluated on the quotient determined by the common visit.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab Competitor CenterUpdate Sparse
noncomputable section

namespace Strips
variable {χ γ Z : Type} [Fintype χ] [Fintype γ] [Fintype Z] [Nonempty Z] [DecidableEq Z]
  {α ι σ β Ω : Type*} [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α]
  [DecidableEq ι] [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}
  {s : Budget.Scale} {G : Geometry χ γ} {p : χ → ℝ}
  {lift : ι ↪ χ} {c : ι → ℝ} {n : ℕ} {a ζ : ℝ}
  {ε b : γ → ℝ} {d : γ → ℕ} {v : γ → Sparse.Data χ n} {z : Z → ι → ℝ}

abbrev Entries (χ γ : Type) [Fintype χ] (n : ℕ) := γ × FieldIndex n (Fintype.card χ)

def extra (G : Geometry χ γ) (lift : ι ↪ χ) (a : ℝ) (ε : γ → ℝ) (ζ : ℝ)
    (d : γ → ℕ) (v : γ → Sparse.Data χ n) (k : Entries χ γ n) :=
  entry (G.factor k.1) a (ε k.1) ζ (d k.1) (v k.1) k.2 ∘ lift

omit [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype Z] [Nonempty Z] [DecidableEq Z] in
theorem combined_eq :
    combined G lift z a ε ζ d v = Sum.elim z (extra G lift a ε ζ d v) := by
  funext k
  rcases k with _ | ⟨u, i⟩ <;> rfl

variable {H : Entries χ γ n → Type} {W : ∀ i, H i → Type}
  [∀ i, Fintype (H i)] [∀ i j, Fintype (W i j)]
  {δ : ℝ} (A : Frame D r t Ω)
  (P : ∀ k, Survey (count a (BaseField.span ζ (d k.1)) (G.factor k.1) k.2.1)
    D.q (angles a (ε k.1) ζ (d k.1) (v k.1) k.2 lift) δ (H k) (W k))

def bill (k : Entries χ γ n) (i : H k) (j : W k i) (o : Ω) :=
  (P k).bill (table D.A (A.V o).f) i j

theorem profile (hr : Reset s G p lift c) (hq : D.q = p ∘ lift)
    (hs : ∀ u, Series s (G.outside u) (G.available u) (edge (G.scaled u) p)
      (G.factor u) a (ε u) ζ (b u) (d u) (v u))
    (hz : ∀ i j, ∃ k, edge G.base p (lift i) (lift j) ≤ 4 * |z k i - z k j|)
    (hβ : s.p (-1) ≤ Sparse.beta 4 (Fintype.card Z))
    (ha : 4 * a ≤ Sparse.beta 4 (Fintype.card Z))
    (hδ : 0 ≤ δ) (hcost : (Nat.clog 2 (n ^ 2) : ℝ) * δ ≤ 1 / 2)
    (B : ∀ i j, A.Windows (W i j)) (height : ∀ i, H i → ℝ)
    (measured : ∀ o ∈ A.ν.support,
      A.B o = A.integral z o + ∑ i, ∑ j, (B i j).charge (height i j) o)
    (rounding : ∀ o ∈ A.ν.support, ∀ i j k,
      bill A P i j k o / 2 ≤ 2 * height i j * (B i j).prob k * (B i j).mass k o ∧
      2 * height i j * (B i j).prob k * (B i j).mass k o ≤ bill A P i j k o) :
    A.Profile z (extra G lift a ε ζ d v) B height (bill A P) := by
  have hsep (i j : ι) : basal s c D.q (pull G lift) i j ≤
      4 * univ.sup' univ_nonempty (fun k => |z k i - z k j|) := by
    rw [hq, ← hr.base]
    obtain ⟨k, hk⟩ := hz i j
    exact hk.trans (mul_le_mul_of_nonneg_left
      (le_sup' (fun u => |z u i - z u j|) (mem_univ k)) (by norm_num))
  have bounds (o : Ω) (i : Entries χ γ n) :=
    (hs i.1).bounds (t := i.2)
      (show Live s lift D.q c (pull G lift) (edge (G.scaled i.1) p) (G.factor i.1)
        by rw [hq]; exact hr.live i.1)
      (P i) (table_submodular D.A (A.V o).submodular (partition_of_perm D (.refl _)).separate)
      (by simp [table, (A.V o).normalized]) z (by norm_num : (1 : ℝ) ≤ 4)
      hsep hβ ha hδ hcost
  exact ⟨measured, fun o _ i => (bounds o i).1, fun o _ i => (bounds o i).2.1,
    fun o _ i => (bounds o i).2.2, rounding⟩

end Strips
end
end SFM.LiveProgress
