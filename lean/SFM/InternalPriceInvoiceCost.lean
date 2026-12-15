module

public import SFM.InternalPriceInstallFamily
public import SFM.InternalPriceInvoiceEmpty

/-!
# Charging the deterministic affine forms of a pilot family

Each occupied row pays for its four corners and for two addresses per
position and sorting key. A row without a position costs nothing.
-/

@[expose] public section
namespace SFM.InternalPrice.Install
open Finset FiniteMenu BaseField
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {n P : ℕ} {α ι W : Type} [Fintype W]
    {a : W → List (Instruction α ι)}

def invoice (k g : ℕ) := if k = 0 then 0 else 2*(k*(g+1))+4

theorem invoice_min (k g : ℕ) : k*(g+1) ≤ invoice k g := by
  unfold invoice
  split
  · simp_all
  · omega

theorem invoice_price {g : ℕ} (k : ℕ) (hg : (g:ℝ) ≤ s.p 67) :
    (invoice k g : ℝ) ≤ (k:ℝ) * s.p 68 := by
  rcases Nat.eq_zero_or_pos k with h|h
  · simp [h,invoice]
  have hk : (1:ℝ) ≤ k := by exact_mod_cast h
  have hr : 2*((g:ℝ)+1)+4 ≤ s.p 68 := by
    linarith only [hg,FilterTail.scale_ge s (a := 67) (by decide),
      s.step_le (show (67:ℤ) < 68 by decide)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))
  rw [invoice,ite_eq_right h.ne']
  push_cast
  linarith only [hk]

namespace Family
variable (H : Family s n a)
include H

theorem invoice_total :
    ((∑ w, (if H.positions w = 0 then 0 else 2*(H.positions w*(H.keys w+1))+4) : ℕ) : ℝ) ≤
      s.p 31999750 := by
  rw [Nat.cast_sum]
  refine (sum_le_sum (s := univ) fun w _ => invoice_price (H.positions w) (H.width w)).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right H.total (s.nn _)).trans ?_
  rw [s.mul]
  exact s.mono (by decide)

theorem invoice_bound {G : Global n} (R : Reserve s n P) (w : W) :
    H.positions w * (H.keys w + 1) ≤ G.bound := by
  have ht : (∑ v, invoice (H.positions v) (H.keys v)) ≤ n :=
    Nat.cast_le.mp (H.invoice_total.trans ((s.mono (show (31999750:ℤ) ≤ 32000000 by decide)).trans_eq
      (s.unit.trans R.size)))
  exact (invoice_min _ _).trans ((single_le_sum (f := fun v => invoice (H.positions v) (H.keys v))
    (fun _ _ => Nat.zero_le _) (mem_univ w)).trans (ht.trans G.ground_le))

end Family
end
end SFM.InternalPrice.Install
