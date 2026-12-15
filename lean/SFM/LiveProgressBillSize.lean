module

public import SFM.LiveProgressCoefficient
public import SFM.SlabLocalPrimarySize
public import SFM.EpochCountsSlotCount

/-!
# Number of measured terms in the exchange cost
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate InformationCost Sparse.Parity BaseField.Windows
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  (R : Design H k n d)

abbrev Terms := Direction (Fintype.card V) d ⊕ (Σ j : Entries V κ n, R.Groups j × Rows (n^2))

theorem power_small (h : Large s n) (b : ℕ) (hb : b ≤ 8192) : overhead n ^ b ≤ n := by
  have hx : (overhead n:ℝ)^b ≤ (n:ℝ) :=
    (h.cost b hb).trans ((s.mono (show (1:ℤ) ≤ 32000000 by decide)).trans_eq
      (s.unit.trans h.actual))
  exact_mod_cast hx

theorem group_count (h : Large s n) (j : Entries V κ n) :
    Fintype.card (R.Groups j) ≤ n * 2 := by
  unfold Groups Strips.kinds Families
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have hp : overhead n ≤ n := by simpa using power_small h 1 (by decide)
  exact Nat.mul_le_mul_right _
    ((Sparse.count_le _ _ _ _).trans
      (j.2.1.isLt.le.trans ((h.clog (by decide)).trans hp)))

theorem terms_card {M : FiniteMenu.Global n} (hM : M.Sized) (h : Large s n)
    (he : Fintype.card (Entries V κ n) ≤ overhead n ^ 16) :
    Fintype.card R.Terms ≤ M.bound := by
  unfold Terms
  rw [Fintype.card_sum]
  conv_lhs => rhs; rw [Fintype.card_sigma]
  have hn : 2 ≤ n := h.two
  have hp : 0 < n := by omega
  have hx : 1 ≤ n^2 := Nat.one_le_pow _ _ hp
  have hy : n^2+1 ≤ n^3 := by
    rw [pow_succ]; exact (show n^2+1 ≤ n^2*2 by omega).trans (Nat.mul_le_mul_left _ hn)
  have hr (j : Entries V κ n) : Fintype.card (R.Groups j × Rows (n^2)) ≤ n^5 := by
    unfold Rows
    rw [Fintype.card_prod,Fintype.card_fin,show 5 = 2+3 from rfl,pow_add]
    exact Nat.mul_le_mul ((R.group_count h j).trans
      (by rw [sq]; exact Nat.mul_le_mul_left _ hn)) hy
  have hs := sum_le_sum (s := univ) (fun j _ => hr j)
  rw [sum_const,card_univ,smul_eq_mul] at hs
  have hv := he.trans (power_small h 16 (by decide))
  have hw : n ≤ n^6 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ n + n * n^5 := Nat.add_le_add R.mesh_directions (hs.trans (Nat.mul_le_mul_right _ hv))
    _ ≤ n^6 * 2 := by rw [← pow_succ',show 5 + 1 = 6 from rfl]; omega
    _ ≤ n^7 := by rw [pow_succ n 6]; exact Nat.mul_le_mul_left _ hn
    _ ≤ _ := hM.finite_power (by decide) hp

end
end SFM.LiveProgress.Reset.Design
