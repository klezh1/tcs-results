module
public import SFM.SparseCode
public import SFM.SparseFresh
import Mathlib.Tactic.Positivity

/-!
# Margins for one common signed pilot

The public origin has integral grid displacement. Its two spare end
slots absorb the translations in both independent batches and the
small coding displacement in a large window.
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField BaseField.Slots Widths
noncomputable section

variable {α Z : Type} {m N A : ℕ} {R a u δ : ℝ} {q : α → ℝ} {z : Z → α → ℝ}

structure Guard (N : ℕ) (a u : ℝ) : Prop where
  left : a+u ≤ -9
  right : 9 ≤ a+(N:ℝ)*u-u
  origin : ∃ M : ℕ, a = -(M:ℝ)*u

theorem guard (ha : 0 < A) (hr : 0 < R) (hcover : 1 ≤ (m:ℝ)*R) :
    Guard (24*m*A) (origin m R) (R/A) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by norm_num [h] at hcover
  have hs := div_le_self hr.le (Nat.one_le_cast.mpr ha : (1:ℝ) ≤ A)
  have ht := le_mul_of_one_le_left hr.le (Nat.one_le_cast.mpr hm : (1:ℝ) ≤ m)
  have hlen : ((24*m*A:ℕ):ℝ)*(R/A) = 24 * (m:ℝ)*R := by
    rw [Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ (Nat.cast_pos.mpr ha).ne',
      Nat.cast_mul,Nat.cast_ofNat]
  refine ⟨?_,?_,12*m*A,?_⟩
  · rw [origin]
    linarith only [hcover,hs,ht]
  · rw [origin,hlen]
    linarith only [hcover,hs,ht]
  · rw [origin,Nat.cast_mul,neg_mul,neg_mul,neg_mul,mul_assoc _ (A:ℝ),mul_div_cancel₀ _
      (Nat.cast_pos.mpr ha).ne',Nat.cast_mul,Nat.cast_ofNat]

theorem Guard.margin (G : Guard N a u)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hz : ∀ k i, |z k i| ≤ 8) : Margin N a u q z := by
  constructor
  rintro i ⟨k,s⟩
  cases s <;> simp only [score, Bool.false_eq_true,ite_false,ite_true,
    Pi.add_apply,Pi.sub_apply] <;>
    constructor <;> linarith only [G.left,G.right,hq i,abs_le.mp (hz k i)]

variable [Fintype α]

theorem Guard.safe (G : Guard N a u) (B : Batch m N a δ u q z)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    Tracks N a (midpoint a δ u) u q (Safe.fields N (midpoint a δ u) u δ q) := by
  have hδ : δ ≤ u := by
    rw [B.pitch]
    exact le_mul_of_one_le_left B.tick.le (Nat.one_le_cast.mpr B.phases)
  refine ⟨B.positive,B.mid_range.1,B.mid_range.2,?_⟩
  rintro i ⟨k,s⟩
  have hw := abs_le.mp (Safe.bump_limit B.positive N (midpoint a δ u) δ q k i)
  cases s <;> simp only [score,Bool.false_eq_true,ite_false,ite_true,
    Pi.add_apply,Pi.sub_apply,Safe.fields] <;>
    constructor <;> linarith only [G.left,G.right,hq i,hδ,hw,B.tick]

theorem Guard.zero {β : Type} [Fintype β] [DecidableEq β] (G : Guard N a u)
    (e : β → α) (hu : 0 < u) (δ : ℝ) (q : α → ℝ)
    {f : Finset β → ℝ} {g : β → ℝ} (hf : IsSubmodular f) (he : f ∅ = 0)
    (hg : IsBase f g) (hq : lovasz f (q ∘ e) = ∑ i, (q ∘ e) i * g i) :
    CountSort.energy (masks N (midpoint a δ u) u (q ∘ e)
      (fun k => Safe.fields N (midpoint a δ u) u δ q k ∘ e)) f g = 0 := by
  obtain ⟨M,rfl⟩ := G.origin
  exact Safe.masks_zero e hu M N δ q hf he hg hq

end
end SFM.Sparse
