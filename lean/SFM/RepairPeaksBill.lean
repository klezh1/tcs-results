module

public import SFM.RepairPeaks
public import SFM.RepairSignals

/-!
# Reserving bank calls once per potential event

No argument about calls or signals outside the setup policy is
needed. The input counts are geometric position-field pairs.
-/

@[expose] public section
namespace SFM.Repair.Limits

open Finset InformationCost PriceTransport MeasuredSample MeasuredSample.Mesh.Bin
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {n N m d T k G R C L : ℕ} {α β γ ι Z : Type} [Fintype α]
    [Fintype β] [Fintype ι] [Fintype Z] [DecidableEq α] [DecidableEq β]
    [DecidableEq ι] [LinearOrder γ] {A : Model α β γ ι Z}

theorem peaks_book (h : Large s n) (ha : Fintype.card α ≤ n+1)
    (hz : Fintype.card Z ≤ overhead n ^ 32) (hg : G ≤ overhead n ^ 64)
    (hn : N ≤ overhead n ^ 2) (hp : A.Peaks T) :
    (A.initialBook N).card + A.namesCharge N G ≤
      (2 * (univ.image A.old).card+T+1) * overhead n ^ 256 := by
  have hr := reserve h ha hz hg hn (R := 0) (C := 0) (Nat.zero_le _) (Nat.zero_le _)
  have hu := Model.initial_allowance α Z (univ.image A.old).card T N G 0 0
  rw [zero_mul,add_zero] at hu
  exact (hp.cost N G).trans (hu.trans (Nat.mul_le_mul_left _ hr))

theorem any_book (A : Model α β γ ι Z) : A.Plateaus (Fintype.card α) :=
  ⟨fun _ => univ,fun _ => 0,fun _ => 0,fun _ i h => (h (mem_univ i)).elim,
    fun _ => card_univ.le⟩

theorem jump_bound (h : Large s n) : jumpCap s + 1 ≤ n := by
  have hp := jump_price s (show 8194 ≤ overhead n from
    le_trans (by decide : 8194 ≤ 2^20) (overhead_min n))
  have ht := (mul_le_mul_of_nonneg_right h.unit_cost (s.nn 640384))
  rw [s.mul] at ht
  have hu := (hp.trans ht).trans
    ((s.mono (show (1+640384:ℤ) ≤ 32000000 by decide)).trans_eq (s.unit.trans h.actual))
  exact_mod_cast hu

theorem coarse_bank {k : ℕ} (h : Large s n) (hm : k ≤ 3*n+1) :
    (2*n+1) * (k * overhead n ^ 256) ≤ n^40 := by
  have hn := h.hn
  have hp : 1 ≤ n := by omega
  have hd : 2*n+1 ≤ n^2 := by
    rw [sq]
    have := Nat.mul_le_mul_right n hn
    omega
  have he : k ≤ n^2 := by
    rw [sq]
    have := Nat.mul_le_mul_right n hn
    omega
  refine (Nat.mul_le_mul hd (Nat.mul_le_mul he (overhead_pow h 256 (by decide)))).trans ?_
  rw [← pow_succ,← pow_add]
  exact Nat.pow_le_pow_right hp (by decide)

theorem coarse_phase {u j : ℕ} (h : Large s n) (hu : u ≤ n) (hj : j ≤ jumpCap s) :
    (2*n+1) * ((u*(j+1)+1) * overhead n ^ 256) ≤ n^40 := by
  have hn := h.hn
  have hp : 1 ≤ n := by omega
  have hd : 2*n+1 ≤ n^2 := by
    rw [sq]; have := Nat.mul_le_mul_right n hn; omega
  have he : u*(j+1)+1 ≤ n^3 := by
    have hx := Nat.mul_le_mul hu ((Nat.add_le_add_right hj _).trans (jump_bound h))
    rw [← sq] at hx
    rw [show 3 = 2+1 by decide,pow_succ]
    have := Nat.mul_le_mul_left (n^2) hn
    have hh : 1 ≤ n^2 := Nat.one_le_pow _ _ hp
    omega
  refine (Nat.mul_le_mul hd (Nat.mul_le_mul he (overhead_pow h 256 (by decide)))).trans ?_
  rw [← pow_succ,← pow_add]
  exact Nat.pow_le_pow_right hp (by decide)

end
end SFM.Repair.Limits
