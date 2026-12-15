module

public import SFM.PriorRule

/-!
# Reachable states of a finite-prior rule

The invariant need only be maintained for outcomes of positive conditional
weight that passed each virtual check. An aborting outcome contributes
to the distribution for cost and information, but no further invariant is
needed in order to justify the final answer.
-/

@[expose] public section
namespace SFM.Prior
open Finset Kernels
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] {T t : ℕ}
    (P : Problem Ω Code Q A R Y S) (π : Law Ω ι) (F : Rule ι Q R Y B σ S) (z : σ)

theorem Decision.parent {s : State ι Q σ} (a : Decision ι Q R B σ S s) (e : Letter R B)
    (hw : ∀ i, 0 ≤ s.weight i) (hs : (a.advance P π.sample e).positive) :
    s.positive ∧ ∃ i, 0 < s.weight i ∧ 0 < a.action.prob P π.sample i e := by
  have hh : 0 < ∑ i, s.weight i * a.action.prob P π.sample i e := hs.2
  have he : ∃ i, 0 < s.weight i * a.action.prob P π.sample i e := by
    by_contra! h
    exact hh.not_ge (sum_nonpos fun j _ => h j)
  obtain ⟨i,hi⟩ := he
  have hp := (hw i).lt_of_ne (fun he => by rw [← he, zero_mul] at hi; exact lt_irrefl _ hi)
  have he := (a.action.nonneg P π.sample i e).lt_of_ne
    (fun he => by rw [← he, mul_zero] at hi; exact lt_irrefl _ hi)
  exact ⟨⟨hw,hp.trans_le (single_le_sum (fun j _ => hw j) (mem_univ i))⟩,i,hp,he⟩

namespace Rule

theorem passes_snoc (l : List (Letter R B)) (e : Letter R B) :
    (F.machine P π.sample).passes (State.initial π z) [] (l ++ [e]) ↔
      (F.machine P π.sample).passes (State.initial π z) [] l ∧
      (F.step (F.read P π z l)).action.keep e := by
  let M := F.machine P π.sample
  have hh (s : State ι Q σ) (r : List (Letter R B)) :
      M.passes s s.paid (r ++ [e]) ↔ M.passes s s.paid r ∧
        (F.step (M.finish s s.paid r).1).action.keep e := by
    induction r generalizing s with
    | nil => simp [Machine.passes, Machine.finish, M, machine_act]
    | cons a l ih =>
      let u := (F.step s).advance P π.sample a
      have he : M.act s s.paid = (F.step s).action := F.machine_act P π.sample s
      rw [List.cons_append, Machine.passes, Machine.passes, Machine.finish, he]
      exact (and_congr_right (fun _ => ih u)).trans and_assoc.symm
  exact hh (State.initial π z) l

/-- Local preservation implies the invariant throughout the finite run.
The time argument allows a bound on the number of outstanding batches. -/
theorem invariant (I : ℕ → State ι Q σ → Prop)
    (initial : I 0 (State.initial π z))
    (advance : ∀ j, j < T → ∀ s, I j s → ∀ hs : s.positive, ∀ e,
      (F.decide s hs).action.keep e →
      ((F.decide s hs).advance P π.sample e).positive →
      I (j+1) ((F.decide s hs).advance P π.sample e))
    (l : List (Letter R B)) (ht : l.length ≤ T)
    (hp : (F.read P π z l).positive)
    (hl : (F.machine P π.sample).passes (State.initial π z) [] l) :
    I l.length (F.read P π z l) := by
  induction l using List.reverseRecOn with
  | nil => exact initial
  | append_singleton l e ih =>
    rw [List.length_append, List.length_singleton] at ht ⊢
    rw [read_snoc] at hp ⊢
    rw [passes_snoc] at hl
    have hw (i : ι) : 0 ≤ (F.read P π z l).weight i := by
      rw [read_weight]
      exact Machine.weights_nonneg _ _ _ _ _ _
    have hs := ((F.step _).parent P π e hw hp).1
    have hu := ih (by omega) hs hl.1
    have hv := hl.2
    rw [step, dite_eq_left hs] at hv hp ⊢
    exact advance _ ht _ hu hs e hv hp

theorem paid_read (l : List (Letter R B)) :
    (F.read P π z l).paid.length =
      (F.machine P π.sample).calls (State.initial π z) [] l := by
  have he := (F.finish_state P π.sample (State.initial π z) l).1
  unfold read
  change ((F.machine P π.sample).finish (State.initial π z)
    (State.initial (Q := Q) π z).paid l).1.paid.length = _
  rw [he, Machine.calls_paid]
  exact Nat.zero_add _

theorem full_weight [Fintype R] (a : Point ι R B T) :
    (F.read P π z (List.ofFn a.2)).weight a.1 =
      ((F.machine P π.sample).law P π (State.initial π z) T).p a := by
  rw [read_weight]
  rfl

theorem terminal_positive [Fintype R] (a : Point ι R B T)
    (ha : 0 < ((F.machine P π.sample).law P π (State.initial π z) T).p a) :
    (F.read P π z (List.ofFn a.2)).positive := by
  have ht : (List.ofFn a.2).take T = List.ofFn a.2 := List.take_of_length_le (by simp)
  simpa only [ht] using F.read_positive P π z a (le_refl T) ha

end Rule
end
end SFM.Prior
