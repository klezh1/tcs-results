module

public import SFM.RepairInitial

/-!
# Expected cost of initial installations

All rates here use the same overhead parameter as the repairs.
There is space left over for setup costs such as the endpoint reads
and sampled minima, without reducing the reserve of the exponent budget.
-/

@[expose] public section
namespace SFM.Repair

open Finset Budget Resample Movement
open scoped Classical
noncomputable section

variable {s : Scale} {P Q T A K : ℕ}

structure BirthFits (s : Scale) (Q T A K P : ℕ) : Prop where
  sites : (Q : ℝ) ≤ P * s.p 31999680
  transitions : (T : ℝ) ≤ P * s.p 31999936
  factor : (A : ℝ) ≤ P * s.p 64
  high : (K : ℝ) ≤ P * s.p 1920000

private theorem birth_linear {b : ℤ} (hp : 1 ≤ (P : ℝ))
    (hq : (Q : ℝ) ≤ P * s.p b) (hb : b ≤ 31999936) :
    (Q : ℝ) * P ≤ (P : ℝ)^4 * s.p 31999936 := by
  have h₁ : (P : ℝ)^2 ≤ P^4 := pow_le_pow_right₀ hp (by decide)
  refine (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg P)).trans ?_
  rw [mul_right_comm, ← sq]
  exact mul_le_mul h₁ (s.mono hb) (s.nn _) (by positivity)

private theorem birth_quadratic (h : BirthFits s Q T A K P) :
    (Q : ℝ) * (P * (A : ℝ)^2) ≤ (P : ℝ)^4 * s.p 31999936 := by
  have ha := pow_le_pow_left₀ (Nat.cast_nonneg _) h.factor 2
  refine (mul_le_mul h.sites (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg P))
    (by positivity) (mul_nonneg (Nat.cast_nonneg _) (s.nn _))).trans ?_
  rw [show P * s.p 31999680 * (P * ((P : ℝ) * s.p 64) ^ 2) =
    (P : ℝ)^4 * (s.p 31999680 * s.p 64 * s.p 64) by ring,
    s.mul, s.mul]
  exact mul_le_mul_of_nonneg_left (s.mono (by decide)) (by positivity)

theorem initial_price (hp : 1 ≤ P) (ho : 64 * (P : ℝ)^4 ≤ s.p 1)
    (h : BirthFits s Q T A K P) {aux : ℝ}
    (haux : aux ≤ 16 * (P : ℝ)^4 * s.p 31999936) :
    (Program.initialBill Q T A K P : ℝ) + aux ≤ s.p 1 * s.p 31999936 := by
  have hp' : 1 ≤ (P : ℝ) := by exact_mod_cast hp
  have hQ := birth_linear hp' h.sites (by decide)
  have hK := birth_linear hp' h.high (by decide)
  have hT := birth_linear hp' h.transitions (by decide)
  have hB := birth_quadratic h
  have hP : (P : ℝ) ≤ (P : ℝ)^4 * s.p 31999936 :=
    (le_self_pow₀ hp' (by decide : (4:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) (step_of_small _ _ (by decide)))
  have hQ' := (le_mul_of_one_le_right (Nat.cast_nonneg Q) hp').trans hQ
  have hov := mul_le_mul_of_nonneg_right ho (s.nn 31999936)
  unfold Program.initialBill
  push_cast
  linarith only [hQ, hK, hT, hB, hP, hQ', hov, hp', haux]

namespace Program

variable {α ι J : Type*} {β : Type} [Fintype α] [DecidableEq β]
  (p : Program α J ι β) {x : Layout α J} {u : Reset}

theorem installation_price (hl : p.Local P u x) {G : ι → Finset (Finset β)}
    (hs : p.Initial x G P T) (h : List (Finset β))
    (hp : 1 ≤ P) (ho : 64 * (P : ℝ)^4 ≤ s.p 1)
    (hf : BirthFits s (univ.image x.pos).card T u.factor u.large P)
    {aux : ℝ} (haux : aux ≤ 16 * (P : ℝ)^4 * s.p 31999936) :
    ((fresh h (p.first x G)).length : ℝ) + aux ≤ s.p 1 * s.p 31999936 :=
  (add_le_add_left (Nat.cast_le.mpr ((fresh_card _ _).trans (p.initial_count hl hs))) _).trans
    (initial_price hp ho hf haux)

end Program

variable {Ω : Type*} [Fintype Ω]

theorem sum_cost {r : ℝ} {α : Type*} (L : List α) (f : α → ℝ)
    (h : ∀ x ∈ L, f x ≤ r) : (L.map f).sum ≤ r * L.length := by
  induction L with
  | nil => simp
  | cons x l ih =>
    have h₁ := h x List.mem_cons_self
    have h₂ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_succ, mul_add, mul_one]
    linarith only [h₁, h₂]

theorem expected_cost (μ : Law Ω) {r : ℝ} {α : Type*} (L : Ω → List α) (f : Ω → α → ℝ)
    (h : ∀ w, 0 < μ.p w → ∀ x ∈ L w, f w x ≤ r) :
    avg μ (fun w => ((L w).map (f w)).sum) ≤
      r * avg μ (fun w => ((L w).length : ℝ)) := by
  rw [← avg_scale]
  exact avg_mono μ (fun w hw => sum_cost (L w) (f w) (h w hw))

end
end SFM.Repair
