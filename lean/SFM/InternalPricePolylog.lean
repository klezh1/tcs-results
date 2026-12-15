module

public import SFM.InternalPriceInvoiceCost
public import SFM.InformationCostLargePrice

/-!
# Smaller costs for the sparse angular grid

When the mesh ratio is only polylogarithmic, the comparison list and
the calibrated and fixed addresses are all linear in positions up to
explicit powers of the logarithmic factor.
-/

@[expose] public section
namespace SFM.InternalPrice.Install
open Finset FiniteMenu BaseField BaseField.Slots InformationCost
open scoped Classical
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {n k g : ℕ} {a : List (Instruction α ι)} {S : Scene α ι B Z}

theorem poly_keys [Nonempty Z] (S : Scene α ι B Z)
    (hz : mult Z ≤ (InformationCost.pool n:ℝ))
    (hu : S.h / S.u ≤ (InformationCost.overhead n:ℝ)^32) :
    (S.keys.length:ℝ) ≤ (InformationCost.overhead n:ℝ)^1057 := by
  have h₀ : 0 ≤ S.h / S.u :=
    div_nonneg (S.tracks.positive.le.trans S.pitch) S.tracks.positive.le
  have hb : (28:ℝ) ≤ InformationCost.overhead n := by
    exact_mod_cast (by decide : 28 ≤ 2^20).trans (overhead_min n)
  refine S.key_count.trans ((mul_le_mul
    (mul_le_mul hb hz (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hu h₀ (by positivity)).trans ?_)
  rw [InformationCost.pool,Nat.cast_pow,← pow_succ',← pow_add]

private theorem polynomial (x y k d : ℝ) (hx : 8 ≤ x) (hy : 1 ≤ y)
    (hk : 1 ≤ k) (hg : (g:ℝ) ≤ y) (hd : d ≤ x) :
    d*k*(1+(g:ℝ)^2) + 2*g + (g:ℝ)^2 ≤ x*x*(y^2)*k := by
  have hp : 0 ≤ x := by linarith only [hx]
  have ha := pow_le_pow_left₀ (Nat.cast_nonneg _) hg 2
  have hb : y ≤ y^2 := le_self_pow₀ hy (by decide)
  have hc : 1+(g:ℝ)^2 ≤ 2*y^2 := by linarith only [hy,ha,hb]
  have hk' : 0 ≤ k := by linarith only [hk]
  have hm := mul_le_mul (mul_le_mul_of_nonneg_right hd (show 0 ≤ k by linarith only [hk])) hc
    (by positivity) (mul_nonneg hp hk')
  have hn : y^2 ≤ x*k*y^2 :=
    le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le (by linarith only [hx]) hk)
  have hq := mul_le_mul_of_nonneg_right hx
    (mul_nonneg (mul_nonneg hp hk') (sq_nonneg y))
  linarith only [hm,hn,hq,ha,hb,hg,sq_nonneg y]

theorem poly_work_height {l : ℕ} (hk : 1 ≤ k) (hn : l ≤ n) (hg : (g:ℝ) ≤ (InformationCost.overhead n:ℝ)^1057) :
    (work k (Nat.clog 2 l) g : ℝ) ≤ (InformationCost.overhead n:ℝ)^2116*k := by
  have hp : (8:ℝ) ≤ InformationCost.overhead n := by
    exact_mod_cast (show 8 ≤ 2^20 by decide).trans (overhead_min n)
  have hl : Nat.clog 2 l + 1 ≤ InformationCost.overhead n :=
    (Nat.succ_le_succ (Nat.clog_mono_right 2 hn)).trans
      (by simpa using clog_overhead (n:=n) (show 1 ≤ 64 by decide))
  rw [work]
  push_cast
  have he := polynomial _ _ (k:ℝ) ((Nat.clog 2 l:ℝ)+1) hp
    (one_le_pow₀ (overhead_real n)) (by exact_mod_cast hk) hg (by exact_mod_cast hl)
  rw [← sq (InformationCost.overhead n:ℝ),← pow_mul,← pow_add] at he
  exact he

theorem poly_work (hk : 1 ≤ k) (hn : k ≤ n) (hg : (g:ℝ) ≤ (InformationCost.overhead n:ℝ)^1057) :
    (work k (Nat.clog 2 k) g : ℝ) ≤ (InformationCost.overhead n:ℝ)^2116*k :=
  poly_work_height hk hn hg

theorem poly_invoice (k : ℕ) (hg : (g:ℝ) ≤ (InformationCost.overhead n:ℝ)^1057) :
    (invoice k g : ℝ) ≤ (InformationCost.overhead n:ℝ)^1058*k := by
  rcases Nat.eq_zero_or_pos k with hk|hk
  · simp [hk,invoice]
  have hp : (8:ℝ) ≤ InformationCost.overhead n := by
    exact_mod_cast (show 8 ≤ 2^20 by decide).trans (overhead_min n)
  have hr : 2*((g:ℝ)+1)+4 ≤ (InformationCost.overhead n:ℝ)^1058 := by
    have he := mul_le_mul_of_nonneg_right hp (pow_nonneg (Nat.cast_nonneg (InformationCost.overhead n)) 1057)
    rw [← pow_succ',show (1057:ℕ)+1=1058 by decide] at he
    linarith only [he,hg,one_le_pow₀ (n:=1057) (overhead_real n)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))
  rw [invoice,ite_eq_right hk.ne']
  push_cast
  linarith only [show (1:ℝ) ≤ k by exact_mod_cast hk]

set_option exponentiation.threshold 2116 in
theorem poly_passes (hs : S.n = n) (hd : S.depth ≤ InformationCost.pool n) :
    (S.K:ℝ) ≤ (InformationCost.overhead n:ℝ)^1028 := by
  have hb := Nat.mul_le_mul
    (Nat.mul_le_mul ((show 4096 ≤ 2^20 by decide).trans (overhead_min n)) hd)
    (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left (Sparse.levels n)
      (show 0 < 2^20 by decide)).trans (levels_twice (show n ≤ 2*n by omega))) 3)
  rw [InformationCost.pool,← pow_succ',← pow_add] at hb
  rw [Scene.K,hs]
  exact_mod_cast hb

set_option exponentiation.threshold 2116 in
theorem poly_cost (hs : S.n = n) (hd : S.depth ≤ InformationCost.pool n)
    (hr : S.Ready a) : (Schedule.cost a n:ℝ) ≤ (InformationCost.overhead n:ℝ)^1030*a.length := by
  have hp (I : Instruction α ι) (hi : I ∈ a) :
      I.overhead (Parameters.repeats n) ≤ InformationCost.overhead n ^ 1030 := by
    have h : I.passes ≤ InformationCost.overhead n ^ 1028 := ((hr.1 I hi).2).trans
      (by exact_mod_cast poly_passes hs hd)
    have hb := Nat.mul_le_mul (Large.repeat_count n)
      (Nat.mul_le_mul ((show 4 ≤ 2^20 by decide).trans (overhead_min n)) h)
    rw [← pow_succ',← pow_succ'] at hb
    exact hb
  have ht : Schedule.cost a n ≤ InformationCost.overhead n ^ 1030*a.length := by
    clear hr
    induction a with
    | nil => simp [Schedule.cost]
    | cons i l ih =>
      have hl := ih (fun j hj => hp j (List.mem_cons_of_mem _ hj))
      rw [List.length_cons,Nat.mul_succ,add_comm]
      exact Nat.add_le_add (hp i List.mem_cons_self) hl
  exact_mod_cast ht

end
end SFM.InternalPrice.Install
