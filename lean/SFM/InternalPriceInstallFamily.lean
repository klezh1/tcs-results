module

public import SFM.InternalPriceInstallScene

/-!
# The installation bound of a complete primary trial

Window scenes may have different label and coordinate types. No
interleaving of a later price experiment enters the charge. Even a
product of eight polylogarithmic indices of prepared trials fits the
startup quota.
-/

@[expose] public section
namespace SFM.InternalPrice.Install
open Finset FiniteMenu FiniteMenu.Parameters BaseField
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {n P : ℕ} {α ι W : Type} [Fintype W]
  {G : Global n} {a : W → List (Instruction α ι)}

namespace Reserve
variable (R : Reserve s n P) {B Z : W → Type} [∀ w, Fintype (B w)]
    [∀ w, DecidableEq (B w)] [∀ w, Fintype (Z w)] [∀ w, Nonempty (Z w)]
    [DecidableEq α] (T : ∀ w, Scene α ι (B w) (Z w))

def family (k : W → ℕ) (hk : (∑ w, (k w : ℝ)) ≤ P * s.p 31999680)
    (he : ∀ w, k w = 0 → a w = []) (hsize : ∀ w, k w ≤ n)
    (hn : ∀ w, (T w).n = n) (hd : ∀ w, (T w).depth ≤ P)
    (hz : ∀ w, Fintype.card (Z w) ≤ P)
    (hu : ∀ w, (T w).h / (T w).u ≤ s.p 65)
    (hl : ∀ w, (a w).length ≤ work (k w) (Nat.clog 2 (k w)) (T w).keys.length)
    (hr : ∀ w, (T w).Ready (a w)) : Family s n a where
  positions := k
  depth w := Nat.clog 2 (k w)
  keys w := (T w).keys.length
  empty := he
  total := R.total hk
  levels w := R.depth (hsize w)
  width w := R.keys (T w) (hz w) (hu w)
  length := hl
  passes w I hI := by
    have hp := Nat.cast_le (α := ℝ) |>.mpr (((hr w).1 I hI).2)
    rw [Scene.K, hn w] at hp
    exact hp.trans (R.passes (hd w))
  ground w I hI := (((hr w).2 I hI).2).trans_eq (hn w)
  capped w I hI := hn w ▸ ((hr w).2 I hI).1

end Reserve

namespace Family
variable (H : Family s n a) (R : Reserve s n P)
include H R

theorem charge : (Schedule.cost (pool a) n : ℝ) ≤ s.p 31999832 :=
  H.list_cost R.repetitions

theorem install (hs : G.Sized) (hc : capacity n ≤ G.bound) : Schedule.Fits (pool a) G :=
  H.fits R.size hs hc R.repetitions

end Family

theorem aggregate {I : Type} [Fintype I] (R : Reserve s n P)
    (hi : Fintype.card I ≤ P ^ 8) (C : I → ℝ) (hc : ∀ i, C i ≤ s.p 31999832) :
    (∑ i, C i) ≤ s.p 31999936 := by
  have he : (P:ℝ) ^ 8 ≤ s.p 8 := by
    calc
      _ ≤ s.p 1 ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg _) R.tiny _
      _ = _ := by
        rw [show (8:ℕ) = 2+2+2+2 by decide,pow_add,pow_add,pow_add,sq,
          s.mul,s.mul,s.mul,s.mul]
        rfl
  have ht : (Fintype.card I : ℝ) ≤ s.p 8 :=
    (show (Fintype.card I : ℝ) ≤ (P:ℝ)^8 by exact_mod_cast hi).trans he
  refine (sum_le_sum (s := univ) fun i _ => hc i).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ht (s.nn _)).trans ?_
  rw [s.mul]
  exact s.mono (by decide)

end
end SFM.InternalPrice.Install
