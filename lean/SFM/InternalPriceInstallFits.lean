module

public import SFM.InternalPriceInstallSize

/-!
# Installing one public word for an entire family

All phases use the same repetition allowance. The paid query count
is a sum over actual occurrences, including duplicates. The size of
the public alphabet and the cap on physical measurements are checked
separately.
-/

@[expose] public section
namespace SFM.InternalPrice.Install
open Finset FiniteMenu FiniteMenu.Parameters BaseField
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {n : ℕ} {α ι W : Type} [Fintype W]
  {G : Global n}

def pool (a : W → List (Instruction α ι)) :=
  (univ : Finset W).toList.flatMap a

theorem member {a : W → List (Instruction α ι)} (I : Instruction α ι) :
    I ∈ pool a ↔ ∃ w, I ∈ a w := by simp [pool]

theorem size (a : W → List (Instruction α ι)) :
    (pool a).length = ∑ w, (a w).length := by
  rw [pool,List.length_flatMap, Finset.sum_map_toList]

theorem overhead {I : Instruction α ι} (hp : (I.passes : ℝ) ≤ s.p 1)
    (hr : (repeats n : ℝ) + 1 ≤ s.p 10) : (I.overhead (repeats n) : ℝ) ≤ s.p 12 := by
  change (((repeats n + 1) * (4 * I.passes) : ℕ) : ℝ) ≤ _
  push_cast
  rw [mul_left_comm]
  have h := mul_le_mul hr hp (Nat.cast_nonneg _) (s.nn _)
  rw [s.mul] at h
  linarith only [h,s.nn (10+1),s.step_le (show (10:ℤ) + 1 < 12 by decide)]

theorem cost {a : List (Instruction α ι)}
    (hp : ∀ I ∈ a, (I.passes : ℝ) ≤ s.p 1)
    (hr : (repeats n : ℝ) + 1 ≤ s.p 10) :
    (Schedule.cost a n : ℝ) ≤ a.length * s.p 12 := by
  induction a with
  | nil => simp [Schedule.cost]
  | cons I a ih =>
    have hh := overhead (hp I List.mem_cons_self) hr
    have hl := ih (fun J hJ => hp J (List.mem_cons_of_mem _ hJ))
    simp only [Schedule.cost,List.map_cons,List.sum_cons,List.length_cons,
      Nat.cast_add,Nat.cast_one] at hl hh ⊢
    rw [add_mul,one_mul,add_comm _ (s.p _)]
    exact add_le_add hh hl

theorem steps (hn : s.n = n) {I : Instruction α ι}
    (hx : Fintype.card I.X ≤ n) (hp : (I.passes : ℝ) ≤ s.p 1) :
    Fintype.card I.X * I.passes + 2 ≤ n^64 := by
  have hs := Rates.size_limit s hn
  have hk : I.passes ≤ n :=
    Nat.cast_le.mp (hp.trans ((s.mono (by decide : (1:ℤ) ≤ 32000000)).trans_eq
      (s.unit.trans hn)))
  have hh : 2 ≤ n^2 := by nlinarith only [hs]
  calc
    _ ≤ n*n+2 := Nat.add_le_add_right (Nat.mul_le_mul hx hk) _
    _ ≤ n^3 := by
      rw [pow_succ]
      have he := Nat.mul_le_mul_left (n^2) (by omega : 2 ≤ n)
      rw [sq] at he hh ⊢
      omega
    _ ≤ n^64 := Nat.pow_le_pow_right (by omega) (by decide)

namespace Family
variable {a : W → List (Instruction α ι)} (H : Family s n a)
include H

theorem length_pool : ((pool a).length : ℝ) ≤ s.p 31999817 := by
  rw [size,Nat.cast_sum]
  exact H.count

theorem list_cost (hr : (repeats n : ℝ) + 1 ≤ s.p 10) :
    (Schedule.cost (pool a) n : ℝ) ≤ s.p 31999832 := by
  have hp (I : Instruction α ι) (h : I ∈ pool a) : (I.passes : ℝ) ≤ s.p 1 := by
    obtain ⟨w,hw⟩ := (member I).mp h
    exact H.passes w I hw
  refine (cost hp hr).trans
    ((mul_le_mul_of_nonneg_right H.length_pool (s.nn _)).trans ?_)
  rw [s.mul]
  exact s.mono (by decide)

theorem fits (hn : s.n = n) (hs : G.Sized) (hc : capacity n ≤ G.bound)
    (hr : (repeats n : ℝ) + 1 ≤ s.p 10) : Schedule.Fits (pool a) G := by
  have h := Rates.size_limit s hn
  have hl : (pool a).length ≤ n :=
    Nat.cast_le.mp (H.length_pool.trans ((s.mono (by decide :
      (31999817:ℤ) ≤ 32000000)).trans_eq (s.unit.trans hn)))
  have hp : Schedule.cost (pool a) n ≤ n :=
    Nat.cast_le.mp ((H.list_cost hr).trans ((s.mono (by decide :
      (31999832:ℤ) ≤ 32000000)).trans_eq (s.unit.trans hn)))
  refine ⟨by omega,hs,hc,hl.trans (Nat.le_self_pow (by decide) n),hp.trans G.ground_le,?_,?_⟩
  · intro I hI
    obtain ⟨w,hw⟩ := (member I).mp hI
    exact steps hn (H.ground w I hw) (H.passes w I hw)
  · intro I hI
    obtain ⟨w,hw⟩ := (member I).mp hI
    exact H.capped w I hw

end Family
end
end SFM.InternalPrice.Install
