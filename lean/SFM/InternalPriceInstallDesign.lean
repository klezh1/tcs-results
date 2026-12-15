module

public import SFM.InternalPricePositions
public import SFM.InternalPriceInstallFamily

/-!
# The paid installation of a physical parity family

The sorting and terminal instructions come from the actual designs.
Their unchanged support includes empty windows with zero comparisons.
-/

@[expose] public section
namespace SFM.InternalPrice.Install.Reserve
open Finset BaseField BaseField.Windows FilterPilot
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {n P : ℕ} {α ι σ W : Type}
    [Fintype α] [Fintype ι] [Fintype W] [DecidableEq α] [DecidableEq ι]
    (R : Reserve s n P) (D : Slab.Layout α ι σ)
    {B Z Y : W → Type} [∀ w, Fintype (B w)] [∀ w, DecidableEq (B w)]
    [∀ w, Fintype (Z w)] [∀ w, Nonempty (Z w)] [∀ w, Fintype (Y w)]
    {h : ℝ} {index : W → ℤ}
    (S : ∀ w, Scene α ι (B w) (Z w))
    (F : ∀ w, (S w).Witness (Y w))
    (T : ∀ w, (S w).Design (block D h (index w)))

def built (hp : Parity index) (hh : 0 < h)
    (hI : Fintype.card ι ≤ n)
    (hk : ((univ.image D.q).card : ℝ) ≤ P * s.p 31999680)
    (hc : ∀ w, ∀ i ∈ block D h (index w), (S w).q ((S w).label i) = D.q i)
    (ht : ∀ w, (T w).Built (F w) (prior D h (index w)))
    (hn : ∀ w, (S w).n = n) (hd : ∀ w, (S w).depth ≤ P)
    (hz : ∀ w, Fintype.card (Z w) ≤ P)
    (hu : ∀ w, (S w).h / (S w).u ≤ s.p 65) :
    Family s n (fun w => (T w).acts) := by
  let k := fun w => (S w).positions (block D h (index w))
  have he (w) : k w = (Runs.occupied D.q (block D h (index w))).card :=
    positions_eq D (S w) (index w) h (hc w)
  have count : (∑ w, (k w : ℝ)) ≤ P * s.p 31999680 := by
    rw [← Nat.cast_sum]
    simp_rw [he]
    exact (Nat.cast_le.mpr (position_count D hp hh)).trans hk
  exact R.family S k count (fun w => (ht w).empty)
    (fun w => ((S w).positions_le _).trans ((block_length D).trans hI))
    hn hd hz hu (fun w => (ht w).length) (fun w => (ht w).ready)

end
end SFM.InternalPrice.Install.Reserve
