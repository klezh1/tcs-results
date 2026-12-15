module
public import SFM.SparseBoardEnergy
public import SFM.SparseSceneList
import Mathlib.Tactic.Positivity

/-!
# The pilot charge in the local minor

In a large window the common phase is immaterial. No energy event
is needed for that phase. All remaining terms are the actual strip
pair residual and the charge of the fresh signed masks.
-/

@[expose] public section
namespace SFM.Sparse.Board
open Finset BaseField BaseField.Slots Widths Parity SignBase
noncomputable section

theorem aggregate {m R J W F G T B E H : ℝ} (hm : 1 ≤ m) (hR : 0 ≤ R)
    (hJ : 0 ≤ J) (hW : W ≤ J) (hF : F ≤ 2*T) (hG : G = E+B)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hH : 0 ≤ H) :
    W + (8*m*R*F + G) + R*H ≤ 16*m * ((J+B) + R*T + E + R*H) := by
  have hm' : 0 ≤ m := zero_le_one.trans hm
  have hp := mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 8*m*R)
  have hs := le_mul_of_one_le_left (by positivity : 0 ≤ J+B+E+R*H)
    (show 1 ≤ 16*m by linarith only [hm])
  linarith only [hW,hG,hp,hs]

variable {α Y Z : Type} [Fintype α] [DecidableEq α] [Fintype Y] [Fintype Z]
  {s : Budget.Scale} {m N M : ℕ} {R a δ u : ℝ} {q : α → ℝ}
  {y : Y → α → ℝ} {z : Z → α → ℝ} {f : Finset α → ℝ}
  {p : Fin 2} {w : Rows M} {g : Region R p w q → ℝ}

def storedBill (s : Budget.Scale) (R : ℝ) (p : Fin 2) (w : Rows M) (q : α → ℝ)
    (f : Finset α → ℝ) (g : Region R p w q → ℝ) (z : Z → α → ℝ)
    (N : ℕ) (a δ u : ℝ) (k : Fin m) :=
  if R ≤ s.n ^ ((-1:ℝ)/3) then shiftBill R p w q f g z N a δ u k else 0

variable (B : Board m N a δ u q y z)
  (hg : IsBase (restricted R p w q f) g)
  (hq : lovasz (restricted R p w q f) (q ∘ labels R p w q) =
     ∑ i, (q ∘ labels R p w q) i * g i)
include B hg

omit [Fintype Y] in
theorem stored_nn (s : Budget.Scale) (k : Fin m) :
    0 ≤ storedBill s R p w q f g z N a δ u k := by
  rw [storedBill]
  split
  · exact B.stored.shift_nn hg k
  · exact le_rfl

include hq

theorem contribution (s : Budget.Scale) (hf : IsSubmodular f) (j k : Fin m) :
    u * CountSort.energy (masks N (midpoint a δ u) u (q ∘ labels R p w q)
      (fun t => fields s R N a δ u j k q y z t ∘ labels R p w q))
        (restricted R p w q f) g =
    shiftBill R p w q f g y N a δ u j + storedBill s R p w q f g z N a δ u k := by
  rw [B.energy s R j k (labels R p w q) (minor_submodular _ hf _)
    (minor_empty _ _ _) hg hq,mul_add,storedBill]
  split
  · rfl
  · rw [mul_zero]; rfl

end
end SFM.Sparse.Board
