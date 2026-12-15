module

public import SFM.PriorPosterior
public import SFM.ExperimentBudget

/-!
# Fresh observations conditional on a launch

A block of observations uses the machine state and the posterior at its
first step. The calculation includes every possible observation in the
block, even when the next administrative step will abort that path.
-/

@[expose] public section
namespace SFM.Prior.Machine

open Finset Kernels
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ : Type} {S : List Q → Type}
    [Fintype ι] [Fintype B] [Fintype R] {T t : ℕ}
    (P : Problem Ω Code Q A R Y S) (M : Machine ι Q R Y B σ S) (π : Law Ω ι) (z : σ)

omit [Fintype ι] [Fintype R] [Fintype B] in
private theorem take_part {E : Type} (l r w : List E) :
    w.take (l ++ r).length = l ++ r ↔
      w.take l.length = l ∧ (w.drop l.length).take r.length = r := by
  constructor
  · intro h
    have h₁ := congrArg (List.take l.length) h
    have h₂ := congrArg (List.drop l.length) h
    simp only [List.length_append, List.take_take, Nat.min_eq_left (Nat.le_add_right _ _),
      List.take_left] at h₁
    simp only [List.length_append, List.drop_take, Nat.add_sub_cancel_left,
      List.drop_left] at h₂
    exact ⟨h₁,h₂⟩
  · rintro ⟨h₁,h₂⟩
    rw [List.length_append, List.take_add, h₁, h₂]

/-- An expectation of a hidden row statistic restricted to one future
observation word, conditional on a reached node. -/
theorem cylinder (a : Point ι R B T) (ht : t ≤ T) (ha : 0 < (M.law P π z T).p a)
    (r : List (Letter R B)) (hr : t + r.length ≤ T) (f : ι → ℝ) :
    let l := (List.ofFn a.2).take t
    let cfg := M.finish z [] l
    Resample.posterior (M.law P π z T) ((M.history P π z T).info t)
      (fun w => if ((List.ofFn w.2).drop t).take r.length = r then f w.1 else 0) a =
      ∑ i, (M.atNode P π z a ht ha).p i * (M.likelihood P π.sample cfg.1 cfg.2 i r * f i) := by
  let l := (List.ofFn a.2).take t
  have hl : l.length = t := by simp [l, ht]
  have hlr : (l ++ r).length ≤ T := by rw [List.length_append, hl]; exact hr
  dsimp only
  rw [Resample.posterior_eq, M.history_mass P π z a ht]
  have he := M.event_sum P π z (l ++ r) hlr f
  have he' : (∑ w : Point ι R B T with (List.ofFn w.2).take (l ++ r).length = l ++ r,
      (M.law P π z T).p w * f w.1) =
      ∑ i, M.weights P π z l i * (M.likelihood P π.sample (M.finish z [] l).1
        (M.finish z [] l).2 i r * f i) := by
    simp only [he, weights_append, mul_assoc]
  simp only [atNode, div_mul_eq_mul_div, ← sum_div]
  refine congrArg (fun u => u / ∑ i, M.weights P π z l i) (Eq.trans ?_ he')
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun w _ => ?_
  have iff := take_part l r (List.ofFn w.2)
  rw [hl] at iff
  have hw : (M.history P π z T).info t w = (M.history P π z T).info t a ↔
      (List.ofFn w.2).take t = l := Iff.rfl
  simp only [iff, hw]
  by_cases hh : (List.ofFn w.2).take t = l <;>
    by_cases hk : ((List.ofFn w.2).drop t).take r.length = r <;>
    simp [hh, hk]

/-- At a fixed launch, the end of a fixed-length batch sees exactly
its recorded word together with the launch prefix. -/
theorem sameAt (u v : Information.Stop (M.history P π z T)) (a : Point ι R B T)
    (k : ℕ) (hend : ∀ w, u.view w = u.view a → v.time w = u.time a + k) :
    Information.SameAt u v a
      (fun w => ((List.ofFn w.2).drop (u.time a)).take k) := by
  intro w w' _ _ hw hw'
  have hw1 := u.view_sound hw
  have hw2 := u.view_sound hw'
  change (List.ofFn w.2).take (u.time a) = (List.ofFn a.2).take (u.time a) at hw1
  change (List.ofFn w'.2).take (u.time a) = (List.ofFn a.2).take (u.time a) at hw2
  simp only [Information.Stop.view, hend w hw, hend w' hw', Prod.mk.injEq, true_and]
  change _ ↔ (List.ofFn w.2).take (u.time a + k) = (List.ofFn w'.2).take (u.time a + k)
  rw [List.take_add, List.take_add, hw1, hw2, List.append_cancel_left_eq]

end
end SFM.Prior.Machine
