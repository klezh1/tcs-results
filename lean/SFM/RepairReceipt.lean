module

public import SFM.RepairPool

/-!
# Separate call and signal bounds on an actual price book

Both the price book and later phases have a polylogarithmic charge
per occupied or moved site. A signal bound retains an additional
linear carrier factor. Single-bin risk is union bounded with the
same count using the group charge instead of the oracle charge.
-/

@[expose] public section
namespace SFM.Repair.Limits

open Finset InformationCost PriceTransport MeasuredSample MeasuredSample.Mesh.Bin
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {n N m d T k G R C L : ℕ} {α β γ ι Z : Type} [Fintype α]
    [Fintype β] [Fintype ι] [Fintype Z] [DecidableEq α] [DecidableEq β]
    [DecidableEq ι] [LinearOrder γ] {A : Model α β γ ι Z}

theorem book (h : Large s n) (ha : Fintype.card α ≤ n+1)
    (hz : Fintype.card Z ≤ overhead n ^ 32) (hg : G ≤ overhead n ^ 64)
    (hn : N ≤ overhead n ^ 2) (hp : A.Plateaus T) :
    (A.initialBook N).card + A.namesCharge N G ≤
      (2 * (univ.image A.old).card+T+1) * overhead n ^ 256 := by
  have hr := reserve h ha hz hg hn (R := 0) (C := 0) (Nat.zero_le _) (Nat.zero_le _)
  have hu := Model.initial_allowance α Z (univ.image A.old).card T N G 0 0
  rw [zero_mul,add_zero] at hu
  exact (Model.install_cost hp N G).trans (hu.trans (Nat.mul_le_mul_left _ hr))

theorem book_signals (h : Large s n) (ha : Fintype.card α ≤ n+1)
    (hz : Fintype.card Z ≤ overhead n ^ 32) (hg : G ≤ (m+1) * overhead n ^ 64)
    (hn : N ≤ overhead n ^ 2) (hp : A.Plateaus T) :
    A.namesCharge N G ≤ (m+1) * ((2 * (univ.image A.old).card+T+1) * overhead n ^ 256) := by
  have hh := (Nat.le_add_left _ _).trans (book h ha hz le_rfl hn hp)
  refine le_trans ?_ (Nat.mul_le_mul_left (m+1) hh)
  rw [Model.namesCharge,Model.namesCharge,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ hg

omit [DecidableEq α] in
theorem per_phase_signals (h : Large s n) (ha : Fintype.card α ≤ n+1)
    (hz : Fintype.card Z ≤ overhead n ^ 32) (hg : G ≤ (m+1) * overhead n ^ 64)
    (hn : N ≤ overhead n ^ 2) (hc : C ≤ overhead n) (u D : ℕ) :
    Model.perPhase α Z N u D C G ≤ (m+1) * ((u*(D+1)+1) * overhead n ^ 256) := by
  refine le_trans ?_ (Nat.mul_le_mul_left (m+1) (per_phase h ha hz le_rfl hn hc u D))
  rw [Model.perPhase,Model.perPhase,mul_left_comm (m+1),mul_left_comm (m+1)]
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
  unfold Model.rate
  have he := Nat.mul_le_mul_left 2 hg
  rw [mul_left_comm] at he
  rw [mul_add]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)) he

omit [DecidableEq α] in
theorem groups_le (hz : Fintype.card Z ≤ overhead n ^ 32) :
    Rows.cardinal Z ≤ overhead n ^ 64 := (groups hz).le (by decide)

theorem paid_bank (h : Large s n) (ha : Fintype.card α ≤ n+1)
    (hz : Fintype.card Z ≤ overhead n ^ 32)
    (hl : L ≤ overhead n) (hr : R ≤ overhead n) (hk : k ≤ overhead n)
    (hn : N ≤ overhead n ^ 2) (hp : A.Plateaus T) (m : ℕ) :
    let calls := (2 * (univ.image A.old).card+T+1) * overhead n ^ 256
    (A.initialBook N).card + A.namesCharge N (maxSetup L R k (Rows.cardinal Z)) ≤ calls ∧
    A.namesCharge N (maxSetupBits m L R k (Rows.cardinal Z)) ≤ (m+1) * calls ∧
    A.namesCharge N (Rows.cardinal Z) ≤ calls :=
  ⟨book h ha hz (setup hz hl hr hk) hn hp,
   book_signals h ha hz (setup_bits hz hl hr hk m) hn hp,
   (Nat.le_add_left _ _).trans (book h ha hz (groups_le hz) hn hp)⟩

omit [DecidableEq α] in
theorem paid_phase (h : Large s n) (ha : Fintype.card α ≤ n+1)
    (hz : Fintype.card Z ≤ overhead n ^ 32)
    (hl : L ≤ overhead n) (hr : R ≤ overhead n) (hk : k ≤ overhead n)
    (hn : N ≤ overhead n ^ 2) (hc : C ≤ overhead n) (u D m : ℕ) :
    let calls := (u*(D+1)+1) * overhead n ^ 256
    Model.perPhase α Z N u D C (maxSetup L R k (Rows.cardinal Z)) ≤ calls ∧
    Model.perPhase α Z N u D C (maxSetupBits m L R k (Rows.cardinal Z)) ≤ (m+1) * calls ∧
    Model.perPhase α Z N u D C (Rows.cardinal Z) ≤ calls :=
  ⟨per_phase h ha hz (setup hz hl hr hk) hn hc u D,
   per_phase_signals h ha hz (setup_bits hz hl hr hk m) hn hc u D,
   per_phase h ha hz (groups_le hz) hn hc u D⟩

end
end SFM.Repair.Limits
