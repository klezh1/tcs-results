module

public import SFM.FiniteMenuFoldProfile
public import SFM.InformationCostLargeBase

/-!
# Numerical reserves for buying all primary profiles

For the first acquisition we count transition positions just once.
On refresh the price is proportional to the total width swept by
marks, independently of the number of transitions in those windows.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch BaseField Repair.Dyadic
open InformationCost
open scoped Classical
noncomputable section

variable {n m : ℕ} {s : Budget.Scale} (h : Large s n)

include h in
theorem directions (hm : Fintype.card (Index m) ≤ n+2) :
    Fintype.card (FoldIndex m s) ≤ (overhead n)^7 := by
  let I := PrimarySlot (Fintype.card (Index m)) (mesh s)
  let p : FoldIndex m s → I × Fin (mesh s + 1) := fun i =>
    (some (i.1,i.2.1), ⟨i.2.2.val,by have := i.1.isLt; have := i.2.2.isLt; omega⟩)
  have hi : Function.Injective p := by
    rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ he
    have he₁ := Option.some.inj (congrArg Prod.fst he)
    have he₂ := congrArg (fun y => y.2.val) he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he₁
    have hk : k = k' := Fin.ext he₂
    rw [hk]
  refine (Fintype.card_le_of_injective p hi).trans ?_
  rw [Fintype.card_prod,Fintype.card_fin,pow_succ]
  exact Nat.mul_le_mul (h.cardinal hm (choose s).choose_spec)
    (h.dyadic_depth (choose s).choose_spec)

theorem restoration_cost {H Z : ℕ} (hz : (Z:ℝ) ≤ s.p 2240000)
    (hh : (H:ℝ)*unit (mesh s) ≤ 4*s.p (-15872000)) :
    ((4*(Z*(2*Repair.jumpCap s+2*H+1))+1:ℕ):ℝ) ≤ s.p 18369000 := by
  have ht : (H:ℝ) ≤ (8194:ℕ)*s.p 16128384 :=
    Repair.lattice_cost ((choose s).choose_spec.subdivisions (b := 0) (by decide))
      hh (by norm_num) (by decide)
  have hj := (Repair.jump_price s (P := 8194) (by decide)).trans
    (mul_le_mul_of_nonneg_left (s.mono (show (640384:ℤ) ≤ 16128384 by decide))
      (Nat.cast_nonneg _))
  have hw : 2*(Repair.jumpCap s:ℝ) + 2*H + 1 ≤ 32776*s.p 16128384 := by
    norm_num at ht hj
    linarith only [ht,hj]
  have hp := mul_le_mul hz hw (by positivity) (s.nn _)
  rw [mul_left_comm, s.mul] at hp
  have h₁ := s.step_le (show (18368384:ℤ) < 18368385 by decide)
  have h₂ := s.step_le (show (18368385:ℤ) < 18368386 by decide)
  have h₃ := s.step_le (show (18368386:ℤ) < 18368387 by decide)
  have h₄ := s.step_le (show (18368387:ℤ) < 18369000 by decide)
  have h₀ := Repair.step_of_small s 18368384 (by decide)
  push_cast
  change _ ≤ 32776*s.p 18368384 at hp
  linarith only [h₀,h₁,h₂,h₃,h₄,hp]

include h in
theorem setup_cost {Q M c : ℕ} (hm : M ≤ n+2)
    (hq : (Q:ℝ) ≤ 863*s.p 31999680)
    (hc : s.p 64 * (c:ℝ) ≤ 8*(2*s.p 64*(Q:ℝ) + 2*bins M*(M:ℝ)) + s.p 64) :
    (c:ℝ) ≤ (overhead n:ℝ)^2 * s.p 31999936 := by
  have hB : 2*(bins M:ℝ) ≤ overhead n := by exact_mod_cast h.bins_count hm
  have hM : (M:ℝ) ≤ 2*s.n := by
    rw [h.actual]
    exact_mod_cast (show M ≤ 2*n by have := h.two; omega)
  have ha := mul_le_mul hB hM (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hb := hq.trans (mul_le_mul_of_nonneg_left
    (s.mono (show (31999680:ℤ) ≤ 31999936 by decide)) (by norm_num))
  have hp := mul_le_mul_of_nonneg_left hb (s.nn 64)
  rw [mul_left_comm, s.mul] at hp
  change _ ≤ 863 * s.p 32000000 at hp
  rw [s.unit] at hp
  have hk : (2^20:ℝ) ≤ overhead n := by exact_mod_cast overhead_min n
  have h₁ : 16*(overhead n:ℝ)+13809 ≤ (overhead n:ℝ)^2 := by nlinarith only [hk]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans s.one_le)
  have h₃ := (s.mono (show (64:ℤ) ≤ 32000000 by decide)).trans_eq s.unit
  apply le_of_mul_le_mul_left _ (s.positive 64)
  rw [mul_left_comm (s.p 64),s.mul,show (64:ℤ)+31999936=32000000 by decide,s.unit]
  linarith only [ha,hp,hc,h₂,h₃]

end
end SFM.LiveProgress.Reset.Projection
