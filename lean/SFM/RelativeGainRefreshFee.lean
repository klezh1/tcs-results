module
public import SFM.RelativeGainSweptRoute

/-!
# Posting charges for a fresh cache

The number of newly paid coordinates is an integer. At a marking with
a nonempty purchase or an actual reset, the increment covers at least
one time step. The credit set aside at birth is available exactly while
the cache has not been installed.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {s : Scale} {G : Grid s n}
    {C : Ground n → Type} {g : Ground n}

theorem Registers.integer (R : Registers s G ι g) (X : ι → SetAt n)
    (b t : ℕ) (ν : Resample.Law ι) (E : Epoch g ι) :
    ∃ k : ℕ, R.installed X b t ν E = (k:ℝ) := by
  let A := R.visit t ν E
  let S := univ.filter fun w : MemoryAt.Position G g => G.radius w.1 ≤ s.p (-960000)
  refine ⟨∑ w ∈ S, if A.piece X b w = MemoryAt.prior X b R.latest w then 0
      else (A.piece X b w).card, ?_⟩
  rw [Nat.cast_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Nat.cast_ite,Nat.cast_zero]

namespace Refresh

variable (π : Input n ι) (b t : ℕ) (ν : Resample.Law ι) (E : Epoch g ι)
    (f : File s G ι C g)

def fee := s.p 1 * f.registers.installed (target π) b t ν E +
    s.p 1 * s.p 24277718 * f.registers.price (target π) b t ν E

def reserved : ℝ :=
  if f.cache = none then 1/2 * s.p 1 * s.p 31999936 else 0

def active := 0 < f.registers.installed (target π) b t ν E ∨
    f.registers.reset (target π) b t ν E

theorem starts (hw : f.registers.watch = none) : active π b t ν E f :=
  .inr fun _ h => by cases hw.symm.trans h

theorem unit (ha : active π b t ν E f) : 1 ≤ fee π b t ν E f := by
  have hs : 1 ≤ s.p 1 := s.pzero.symm.trans_le (s.mono (by decide))
  have ht : 1 ≤ s.p 24277718 := s.pzero.symm.trans_le (s.mono (by decide))
  obtain ⟨z,hz⟩ := f.registers.integer (target π) b t ν E
  unfold fee
  rw [hz,Registers.price]
  split
  · rw [mul_one]
    exact (one_le_mul_of_one_le_of_one_le hs ht).trans
      (le_add_of_nonneg_left (mul_nonneg (s.nn _) (Nat.cast_nonneg _)))
  · next hn =>
    have hp := ha.resolve_right hn
    rw [hz] at hp
    have h : 1 ≤ z := Nat.cast_pos.mp hp
    rw [mul_zero,add_zero]
    exact one_le_mul_of_one_le_of_one_le hs (by exact_mod_cast h)

theorem inactive (ha : ¬active π b t ν E f) :
    f.registers.installed (target π) b t ν E = 0 ∧ ¬f.registers.reset (target π) b t ν E := by
  obtain ⟨z,hz⟩ := f.registers.integer (target π) b t ν E
  exact ⟨le_antisymm (le_of_not_gt fun h => ha (.inl h)) ((Nat.cast_nonneg z).trans_eq hz.symm),
    fun h => ha (.inr h)⟩

end Refresh
end
end SFM.Prior.Control
