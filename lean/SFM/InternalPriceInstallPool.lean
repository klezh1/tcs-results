module

public import SFM.InternalPriceInstallRecord

/-!
# Pooling all the candidate pilot instructions before selection

One family may use different row sets from the next. Each complete
row list occurs as a sublist of the pool, with all multiplicities.
The count and charge of the combined schedule stay within the initial
budget before invoking its public calibration lottery.
-/

@[expose] public section
namespace SFM.InternalPrice.Install
open Finset FiniteMenu FiniteMenu.Parameters BaseField
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {n P : ℕ} {α ι I : Type} [Fintype I]
    {a : I → List (Instruction α ι)} {G : Global n}

theorem sublist (a : I → List (Instruction α ι)) (i : I) : (a i).Sublist (pool a) := by
  obtain ⟨l,r,h⟩ := List.append_of_mem (mem_toList.mpr (mem_univ i))
  rw [pool,h,List.flatMap_append,List.flatMap_cons]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

structure Bundle (s : Budget.Scale) (n : ℕ) (a : I → List (Instruction α ι)) : Prop where
  length : ∀ i, ((a i).length : ℝ) ≤ s.p 31999817
  cost : ∀ i, (Schedule.cost (a i) n : ℝ) ≤ s.p 31999832
  steps : ∀ i, ∀ J ∈ a i, Fintype.card J.X * J.passes + 2 ≤ n^64
  capped : ∀ i, ∀ J ∈ a i, J.Capped n

namespace Bundle

variable (R : Reserve s n P) {W : I → Type} [∀ i, Fintype (W i)]
    {b : ∀ i, W i → List (Instruction α ι)}

include R in
omit [Fintype I] in
theorem of_family (F : ∀ i, Family s n (b i)) :
    Bundle s n (fun i => pool (b i)) := by
  refine ⟨fun i => (F i).length_pool,fun i => (F i).charge R,?_,?_⟩
  · intro i J hJ
    obtain ⟨w,hw⟩ := (member J).mp hJ
    exact Install.steps R.size ((F i).ground w J hw) ((F i).passes w J hw)
  · intro i J hJ
    obtain ⟨w,hw⟩ := (member J).mp hJ
    exact (F i).capped w J hw

variable (Y : Bundle s n a) (hi : Fintype.card I ≤ P ^ 8)

include R hi in
theorem total {e : ℤ} (C : I → ℕ) (hc : ∀ i, (C i:ℝ) ≤ s.p e) :
    ((∑ i, C i : ℕ) : ℝ) ≤ s.p (8 + e) := by
  have he : (P:ℝ) ^ 8 ≤ s.p 8 := by
    calc
      _ ≤ s.p 1 ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg _) R.tiny _
      _ = _ := by
        rw [show (8:ℕ) = 2+2+2+2 by decide,pow_add,pow_add,pow_add,sq,
          s.mul,s.mul,s.mul,s.mul]
        rfl
  have ht : (Fintype.card I : ℝ) ≤ s.p 8 :=
    (show (Fintype.card I : ℝ) ≤ (P:ℝ)^8 by exact_mod_cast hi).trans he
  rw [Nat.cast_sum]
  refine (sum_le_sum (s := univ) fun i _ => hc i).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right ht (s.nn e)).trans_eq (s.mul _ _)

include R Y hi

theorem count : ((pool a).length : ℝ) ≤ s.p 31999825 := by
  rw [Install.size]
  exact total R hi _ Y.length

theorem charge : (Schedule.cost (pool a) n : ℝ) ≤ s.p 31999840 := by
  rw [cost_pool]
  exact total R hi _ Y.cost

theorem linear : (pool a).length ≤ n :=
  Nat.cast_le.mp ((Y.count R hi).trans ((s.mono (by decide :
    (31999825:ℤ) ≤ 32000000)).trans_eq (s.unit.trans R.size)))

theorem fits (hs : G.Sized) (hc : capacity n ≤ G.bound) :
    Schedule.Fits (pool a) G := by
  have h := Rates.size_limit s R.size
  have hp : Schedule.cost (pool a) n ≤ n :=
    Nat.cast_le.mp ((Y.charge R hi).trans ((s.mono (by decide :
      (31999840:ℤ) ≤ 32000000)).trans_eq (s.unit.trans R.size)))
  refine ⟨by omega,hs,hc,(Y.linear R hi).trans (Nat.le_self_pow (by decide) n),
    hp.trans G.ground_le,?_,?_⟩
  · intro J hJ
    obtain ⟨i,hi'⟩ := (member J).mp hJ
    exact Y.steps i J hi'
  · intro J hJ
    obtain ⟨i,hi'⟩ := (member J).mp hJ
    exact Y.capped i J hi'

end Bundle
end
end SFM.InternalPrice.Install
