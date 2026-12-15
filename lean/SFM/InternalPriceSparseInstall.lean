module

public import SFM.InternalPriceInstallDesign
public import SFM.InformationCostLargePrice
public import SFM.SparseJob

/-!
# The installed list on every sparse row

A single parity contains rows outside the active range. Keeping those
rows in the index type lets the phase choices vary without changing
the activation alphabet. Empty jobs add no positions to the charge.
-/

@[expose] public section
namespace SFM.Sparse.Parity
open Finset BaseField Board InternalPrice InformationCost
open scoped Classical
noncomputable section

variable {α ι σ Y Z : Type} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (D : Slab.Layout α ι σ) (p : Fin 2) {R : ℝ}

theorem row_padding (M : ℕ) (hR : 0 < R) :
    Nonempty (BaseField.Padding D.A
      (fun w : Rows M => selected R p w D.q D.order)
      (fun w => priorAtoms D.A R p w D.q) D.order) :=
  FilterPilot.padding D (isParity M p) hR

variable [Fintype Y] [Fintype Z] [Nonempty Z] {s : Budget.Scale} {n M : ℕ}
    {u C : ℝ} {q : ι → ι → ℝ}
    (J : ∀ w : Rows M, Job Y Z s n R u C q D.q D.A
      (priorAtoms D.A R p w D.q) (selected R p w D.q D.order))

def installed (h : Large s n) (hR : 0 < R)
    (hI : Fintype.card ι ≤ n) (hf : Fintype.card (Fields ι Y Z) ≤ pool n)
    (hk : ((univ.image D.q).card : ℝ) ≤ 863 * s.p 31999680) (hu : R / u ≤ s.p 65) :
    Install.Family s n (fun w => (J w).T.acts) := by
  have hn : (863:ℝ) ≤ (pool n:ℝ) := by
    exact_mod_cast (show 863 ≤ 8194 by decide).trans (pool_min n)
  have ht := hk.trans (mul_le_mul_of_nonneg_right hn (s.nn _))
  exact h.reserve_price.built D (fun w => (J w).S) (fun w => (J w).W)
    (fun w => (J w).T) (isParity M p) hR hI ht (fun w => (J w).center)
    (fun w => (J w).built) (fun w => (J w).size)
    (fun w => (J w).depth.trans_le (Nat.le_of_succ_le
      (h.depth_pool (show 5 ≤ 64 by decide)))) (fun _ => hf)
    (fun w => by rw [(J w).height,(J w).pitch]; exact hu)

end
end SFM.Sparse.Parity
