module

public import SFM.PriorLaw

/-!
# Conditioning at the actual start of an experiment

The law of a prefix is computed without conditioning on any future event.
In particular the identity applies even to the last test that crosses
the physical query budget. The formulas use the exact supported signals
and contain no fictitious independent randomness for their outcomes.
-/

@[expose] public section
namespace SFM.Prior.Machine
open Finset Kernels
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ : Type} {S : List Q → Type}
  [Fintype B] [Fintype R] {T t : ℕ}
  (P : Problem Ω Code Q A R Y S) (x : ι → Ω)
  (M : Machine ι Q R Y B σ S)

/-- Sum out the entire unread suffix of a path. -/
theorem prefix_sum (z : σ) (h : List Q) (i : ι) (l : List (Letter R B))
    (hl : l.length ≤ T) :
    (∑ u : Word R B T, M.likelihood P x z h i (List.ofFn u) *
      (if (List.ofFn u).take l.length = l then 1 else 0)) = M.likelihood P x z h i l := by
  induction l generalizing z h T with
  | nil => simpa [likelihood] using M.likelihood_total P x z h i T
  | cons e l ih =>
    cases T with
    | zero => simp at hl
    | succ T =>
      rw [sum_words (fun r => M.likelihood P x z h i r *
        (if r.take (e :: l).length = e :: l then 1 else 0))]
      rw [sum_eq_single_of_mem e (mem_univ _)]
      · simp only [List.length_cons, List.take_succ_cons, List.cons.injEq, true_and,
          likelihood, mul_assoc, ← mul_sum]
        rw [ih _ _ (Nat.le_of_succ_le_succ hl)]
      · intro e' _ hn
        simp [hn]

variable [Fintype ι] (π : Law Ω ι) (z : σ)

/-- Unnormalized conditional row weights after observing a given prefix. -/
def weights (l : List (Letter R B)) (i : ι) :=
  π.weight i * M.likelihood P π.sample z [] i l

omit [Fintype R] in
theorem weights_append (l r : List (Letter R B)) (i : ι) :
    M.weights P π z (l ++ r) i = M.weights P π z l i *
      M.likelihood P π.sample (M.finish z [] l).1 (M.finish z [] l).2 i r := by
  rw [weights, likelihood_append, ← mul_assoc]
  rfl

omit [Fintype R] in
theorem weights_nonneg (l : List (Letter R B)) (i : ι) : 0 ≤ M.weights P π z l i :=
  mul_nonneg (π.nonneg i) (M.likelihood_nonneg P π.sample z [] i l)

theorem event_sum (l : List (Letter R B)) (hl : l.length ≤ T) (f : ι → ℝ) :
    (∑ w : Point ι R B T with (List.ofFn w.2).take l.length = l,
      (M.law P π z T).p w * f w.1) =
      ∑ i, M.weights P π z l i * f i := by
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [weights, ← M.prefix_sum P π.sample z [] i l hl, mul_sum, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  by_cases he : (List.ofFn u).take l.length = l <;> simp [law, he]

/-- The exact mass of the current observation cell. -/
theorem history_mass (a : Point ι R B T) (ht : t ≤ T) :
    Resample.mass (M.law P π z T) ((M.history P π z T).info t) a =
      ∑ i, M.weights P π z ((List.ofFn a.2).take t) i := by
  have hl : ((List.ofFn a.2).take t).length = t := by simp [List.length_take, ht]
  have hh := M.event_sum P π z ((List.ofFn a.2).take t) (hl.le.trans ht) (fun _ => 1)
  simp only [hl, mul_one] at hh
  unfold Resample.mass
  refine Eq.trans ?_ hh
  refine sum_congr ?_ (fun _ _ => rfl)
  exact congrArg (fun dec => @Finset.filter _ (fun w : Point ι R B T =>
    (List.ofFn w.2).take t = (List.ofFn a.2).take t) dec univ) (Subsingleton.elim _ _)

/-- The proportional-likelihood formula for the posterior. Division by
zero gives zero on a null cell, as in the underlying resampling kernel. -/
theorem posterior (a : Point ι R B T) (ht : t ≤ T) (f : ι → ℝ) :
    Resample.posterior (M.law P π z T) ((M.history P π z T).info t) (fun w => f w.1) a =
      (∑ i, M.weights P π z ((List.ofFn a.2).take t) i * f i) /
      ∑ i, M.weights P π z ((List.ofFn a.2).take t) i := by
  rw [Resample.posterior_eq, M.history_mass P π z a ht]
  have hl : ((List.ofFn a.2).take t).length = t := by simp [List.length_take, ht]
  exact congrArg (fun u : ℝ => u / ∑ i, M.weights P π z ((List.ofFn a.2).take t) i)
    (by
      have hh := M.event_sum P π z ((List.ofFn a.2).take t) (hl.le.trans ht) f
      rw [hl] at hh
      refine Eq.trans ?_ hh
      refine sum_congr ?_ (fun _ _ => rfl)
      exact congrArg (fun dec => @Finset.filter _ (fun w : Point ι R B T =>
        (List.ofFn w.2).take t = (List.ofFn a.2).take t) dec univ) (Subsingleton.elim _ _))

theorem positive (a : Point ι R B T) (ht : t ≤ T) (ha : 0 < (M.law P π z T).p a) :
    0 < ∑ i, M.weights P π z ((List.ofFn a.2).take t) i := by
  rw [← M.history_mass P π z a ht]
  exact Resample.mass_pos _ _ ha

/-- Normalize precisely on the reached prefix. -/
def atNode (a : Point ι R B T) (ht : t ≤ T) (ha : 0 < (M.law P π z T).p a) :
    Resample.Law ι where
  p i := M.weights P π z ((List.ofFn a.2).take t) i /
          ∑ j, M.weights P π z ((List.ofFn a.2).take t) j
  nonneg i := div_nonneg (M.weights_nonneg P π z _ i) (M.positive P π z a ht ha).le
  total := by rw [← sum_div, div_self (M.positive P π z a ht ha).ne']

theorem posterior_atNode (a : Point ι R B T) (ht : t ≤ T)
    (ha : 0 < (M.law P π z T).p a) (f : ι → ℝ) :
    Resample.posterior (M.law P π z T) ((M.history P π z T).info t) (fun w => f w.1) a =
      Movement.avg (M.atNode P π z a ht ha) f := by
  rw [M.posterior P π z a ht]
  simp only [Movement.avg, atNode, div_mul_eq_mul_div, ← sum_div]

end
end SFM.Prior.Machine
