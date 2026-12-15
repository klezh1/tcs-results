module

public import SFM.BaseFieldInstruction

/-!
# Bounded transport heights

The public radius uses a dyadic level and one integer numerator on a
fixed mesh, both bounded in terms of the physical ground set size.
-/

@[expose] public section
namespace SFM.BaseField.Instruction
open PriceTransport
noncomputable section

variable {α ι : Type} (I : Instruction α ι)

def Capped (n : ℕ) : Prop :=
  I.depth ≤ n^64 ∧ ∃ z : ℕ, z ≤ n^4 ∧ ∀ i, i ≤ I.depth →
    I.board.height i = 2^(I.depth-i) * (z:ℝ) / (n:ℝ)^3

theorem Capped.radius {I : Instruction α ι} {n : ℕ} (h : I.Capped n)
    (t : ℝ) (j : ℕ) (hj : j < (I.pilot t).len) :
    ∃ a z : ℕ, a ≤ n^64 ∧ z ≤ n^4 ∧
      (I.pilot t).radius j = 2^a * (z:ℝ) / (n:ℝ)^3 := by
  obtain ⟨hd,z,hz,hg⟩ := h
  let b := Board.number.symm (show Fin (Board.total (Sparse.Slot (Fintype.card I.X))
    I.depth (bins (Fintype.card I.X))) from ⟨j,hj⟩)
  refine ⟨I.depth-b.1.val, z, (Nat.sub_le _ _).trans hd, hz, ?_⟩
  change (if e : j < Board.total _ _ _ then I.board.height (Board.number.symm ⟨j,e⟩).1
    else 1) = _
  change j < Board.total (Sparse.Slot (Fintype.card I.X)) I.depth
    (bins (Fintype.card I.X)) at hj
  rw [dite_eq_left hj]
  exact hg _ b.1.isLt.le

end
end SFM.BaseField.Instruction
