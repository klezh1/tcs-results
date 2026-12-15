module

public import SFM.BaseFieldExteriorCoarse

/-!
# Canonical coarse rows require no comparisons off the support
-/

@[expose] public section
namespace SFM.Sparse.Board.Prepared
open Finset BaseField BaseField.Slots Widths Parity Repair
noncomputable section

variable {α Y Z : Type} [Fintype α] [DecidableEq α] [Fintype Y] [Fintype Z]
    {s : Budget.Scale} {n m N M : ℕ} {D : α → α → ℝ} {q : α → ℝ}
    {y : Y → α → ℝ} {z : Z → α → ℝ} {a δ u R C : ℝ} {L : List α}
    (B : Prepared s n m N a δ u R C D q y z)
    (hall : ∀ i, i ∈ L) (hnd : L.Nodup) (hs : L.Pairwise fun i j => q j ≤ q i)
    (hl : L.length ≤ n) (p : Fin 2) (w : Rows M) (j k : Fin m)
    (F G : Finset (Region R p w q))

local notation "K" => B.canon hall hnd hs hl p w j k F G

omit [DecidableEq α] in
theorem coarse_order (hr : ¬ R ≤ s.n ^ ((-1:ℝ)/3))
    {l : List (Fin (selected R p w q L).length)}
    (ho : l.Pairwise fun i j => (K).q j ≤ (K).q i)
    (hy : ∀ i ∈ l, ∀ t, y t ((selected R p w q L).get i) = 0)
    (hf : ∀ i ∈ l, ∀ j ∈ l, (K).q j ≤ (K).q i → j ∈ (K).F → i ∈ (K).F)
    (hg : ∀ i ∈ l, ∀ j ∈ l, (K).q j ≤ (K).q i → j ∈ (K).G → i ∈ (K).G) :
    l.Pairwise (fun i j => (K).scene.key j ≤ (K).scene.key i) := by
  apply ho.imp_of_mem
  intro x v hx hv he
  have hc : category (K).F (K).G v ≤ category (K).F (K).G x := by
    have hf' := hf x hx v hv he
    have hg' := hg x hx v hv he
    unfold category
    split_ifs <;> first | decide | omega | grind
  exact coarse_key hr B.setup.fresh.positive B.setup.guard δ z j k
    (selected R p w q L).get he
    (fun t => (hy x hx t).trans (hy v hv t).symm) hc

end
end SFM.Sparse.Board.Prepared
