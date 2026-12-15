module

public import SFM.PriorStep

/-!
# Compiling the finite-prior decision rule

An analyst may discard a row virtually, reason about every observation
on the retained rows, and use independent finite randomization at any
node. The physical policy never reads a virtual outcome. It has only
paid replies and bits sampled from supported kernels. Disclosures are
fixed after bounding the average over the analytical tree.
-/

@[expose] public section
namespace SFM.Prior
open Finset Kernels
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ : Type} {S : List Q → Type}
  [Fintype B] [Fintype R] [Fintype ι]
  {h : List Q} {d H : ℕ}
  (P : Problem Ω Code Q A R Y S) (x : ι → Ω)

theorem Action.select (fallback : Y) (a : Action ι Q B S h)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hH : a.coins ≤ H)
    (p : Letter R B → Policy Q R Y S a.paid (d - a.calls) (H - a.coins)) :
    ∃ t : Policy Q R Y S h d H,
      (∑ i, w i * a.actual P x d i (fun e => chance P P.prob (x i) (p e))) ≤
        ∑ i, w i * chance P P.prob (x i) t := by
  cases a with
  | ask q =>
    cases d with
    | zero =>
      refine ⟨.output fallback, sum_le_sum fun i _ => ?_⟩
      apply mul_le_mul_of_nonneg_left _ (hw i)
      simpa [actual, credit, calls] using
        (chance_bounds P (x i) (seen := h) (d := 0) (H := H) (.output fallback)).1
    | succ d =>
      refine ⟨.query q (fun r => p (.inl r)), ?_⟩
      simp only [actual_ask, chance, PolicyTrace.reply]
      exact le_rfl
  | signal s =>
    cases H with
    | zero => simp [coins] at hH
    | succ H =>
      refine ⟨.signal s (fun b => p (.inr (.inl b))), ?_⟩
      simp only [actual_signal, chance]
      exact le_rfl
  | draw μ =>
    let ν : Law B B := ⟨id, μ.p, μ.nonneg, μ.total⟩
    obtain ⟨j,hj⟩ := ν.exists_ge fun b =>
      ∑ i, w i * chance P P.prob (x i) (p (.inr (.inr b)))
    refine ⟨p (.inr (.inr j)), ?_⟩
    simp only [actual_draw, mul_sum]
    rw [sum_comm]
    refine le_trans ?_ hj
    exact le_of_eq (sum_congr rfl (fun b _ => by
      simp only [ν, id_eq, mul_sum, mul_left_comm (w _) (μ.p b)]))
  | check ok =>
    refine ⟨p (.inr (.inl true)), sum_le_sum fun i _ => ?_⟩
    apply mul_le_mul_of_nonneg_left _ (hw i)
    rw [actual_check]
    split
    · exact le_rfl
    · exact (chance_bounds P (x i) _).1

/-- Public state may store the entire transcript, the current counters
and a function assigning a latent flag to each row. A physical decision
cannot inspect the flag of the unknown input. -/
structure Machine (ι Q R Y B σ : Type) [Fintype B] (S : List Q → Type) where
  act : σ → (h : List Q) → Action ι Q B S h
  update : σ → Letter R B → σ
  answer : σ → Y

namespace Machine
variable (M : Machine ι Q R Y B σ S)

/-- Analytical reward of a finite continuation. Padding is allowed by
repeated checks of the constant true predicate. -/
def value (z : σ) (h : List Q) (d : ℕ) (T : ℕ) (i : ι) : ℝ :=
  match T with
  | 0 => reward P (P.tag (x i)) (M.answer z)
  | T+1 =>
    let a := M.act z h
    a.actual P x d i (fun e => value (M.update z e) a.paid (d - a.calls) T i)

/-- Any nonnegative row weights are allowed. This includes zero total
mass, and distinguishes rows which happen to encode the same table. -/
theorem compile (T : ℕ) (z : σ) (h : List Q) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hH : T ≤ H) (d : ℕ) :
    ∃ t : Policy Q R Y S h d H,
      (∑ i, w i * M.value P x z h d T i) ≤ ∑ i, w i * chance P P.prob (x i) t := by
  induction T generalizing z h w d H with
  | zero => exact ⟨.output (M.answer z), le_rfl⟩
  | succ T ih =>
    let a := M.act z h
    have hc := a.coins_le
    have ht : T ≤ H - a.coins := by omega
    have aux (e : Letter R B) := ih (M.update z e) a.paid
      (fun i => w i * a.credit P x d i e)
      (fun i => mul_nonneg (hw i) (a.credit_nonneg P x d i e)) ht (d - a.calls)
    choose p hp using aux
    obtain ⟨t, ht'⟩ := a.select P x (M.answer z) w hw (by omega : a.coins ≤ H) p
    refine ⟨t, le_trans ?_ ht'⟩
    simp only [value, Action.actual, mul_sum]
    rw [sum_comm, sum_comm (s := (univ : Finset ι))]
    exact sum_le_sum fun e _ => by simpa only [mul_assoc] using hp e

/-- A single fixed policy suffices for a given prior. -/
theorem one_policy (π : Law Ω ι) (z : σ) (T d : ℕ)
    (h : 4 / 5 ≤ ∑ i, π.weight i * M.value P π.sample z [] d T i) :
    ∃ (n : ℕ) (μ : Law (Policy Q R Y S [] d T) (Fin n)),
      4 / 5 ≤ μ.mean (fun p => π.mean (fun y => chance P P.prob y p)) := by
  obtain ⟨p,hp⟩ := M.compile P π.sample T z [] π.weight π.nonneg le_rfl d
  let μ : Law (Policy Q R Y S [] d T) (Fin 1) :=
    ⟨fun _ => p, fun _ => 1, fun _ => zero_le_one, by simp⟩
  exact ⟨1, μ, by simpa [Law.mean, μ] using h.trans hp⟩

end Machine
end
end SFM.Prior
