module

public import SFM.RestrictionAuditGuard

/-!
# Charging every successful guard

A failed row may disappear at the current test without another registration
on the following tick. Include one extra unit exactly when a positive row
fails. A new such unit after a clean boundary requires a new registration.
Hence this rank never increases, including between successive visits.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Guard
open Finset InformationCost Prior Budget
open scoped Classical
noncomputable section

variable {I L Q σ ε : Type} [Fintype I] [Fintype L]
    (X : L → I → Bool) (c : Bool → L) (s : Scale) (n : ℕ)
    (D : Source I Q σ ε) (r : State I Q σ)

def active := ∃ i, 0 < r.weight i ∧ FilterBirth.atNode X c s n D r i

def rank := remaining X c n D r + if active X c s n D r then 1 else 0

theorem rank_le : rank X c s n D r ≤ n^10 + 1 := by
  unfold rank remaining
  split <;> omega

variable {D r} {u : State I Q σ}

theorem Extends.rank_le (e : Extends D r u)
    (hn : 2 ≤ n) (hL : Fintype.card L ≤ 2*n)
    (h : ∀ i, 0 < u.weight i → 0 < r.weight i) :
    rank X c s n D u ≤ rank X c s n D r := by
  have h₁ : remaining X c n D u ≤ remaining X c n D r :=
    Nat.sub_le_sub_left (e.count_le X c n) _
  by_cases hu : active X c s n D u
  · by_cases hr : active X c s n D r
    · simpa only [rank, ite_eq_left hu, ite_eq_left hr] using Nat.add_le_add_right h₁ 1
    obtain ⟨i,hi,hf⟩ := hu
    have h₂ := e.decrease X c n hn hL (fun ha => hr ⟨i,h i hi,ha⟩) hf
    unfold rank
    split_ifs <;> omega
  · unfold rank
    rw [ite_eq_right hu]
    omega

theorem Extends.rank_lt (e : Extends D r u)
    (hn : 2 ≤ n) (hL : Fintype.card L ≤ 2*n)
    (hr : active X c s n D r)
    (ok : ∀ i, 0 < u.weight i → ¬ FilterBirth.atNode X c s n D r i) :
    rank X c s n D u < rank X c s n D r := by
  have h₁ : remaining X c n D u ≤ remaining X c n D r :=
    Nat.sub_le_sub_left (e.count_le X c n) _
  unfold rank
  rw [ite_eq_left hr]
  split
  next hu =>
    obtain ⟨i,hi,hf⟩ := hu
    have h₂ := e.decrease X c n hn hL (ok i hi) hf
    omega
  · omega

variable {Ω Code A R Y B τ : Type} {S : List Q → Type} [Fintype B]
    (P : Kernels.Problem Ω Code Q A R Y S) (x : I → Ω)
    (p : Plan I Q R Y B σ τ S) (l : List (Letter R B))

theorem finish_le (hn : 2 ≤ n) (hL : Fintype.card L ≤ 2*n)
    (hl : l.length = p.length)
    (hw : D.past (p.finish P x r l).data =
      (D.past r.data).extend P x D.blank (D.owner r) (D.reject r) r p l) :
    rank X c s n D (p.finish P x r l) ≤ rank X c s n D r :=
  (extend_finish P x p l hl hw).rank_le X c s n hn hL
    (fun i hi => pos_of_mul_pos_left hi (p.pilot.likelihood_nonneg P x _ _ i l))

/-- Tests use only the row predicate evaluated before the current
observation. No premise about future macros or stored histories is needed. -/
def check (D : Source I Q σ ε) (r : State I Q σ) : Action I Q B S r.paid :=
  .check fun i => decide (¬ FilterBirth.atNode X c s n D r i)

theorem check_clean (hl : l.length = 1) (hfirst : p.first r = check X c s n D r)
    (hp : p.passes r l) (i : I) (hi : 0 < (p.finish P x r l).weight i) :
    ¬ FilterBirth.atNode X c s n D r i := by
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp hl
  rw [Plan.finish_one] at hi
  rw [Plan.passes_cons P x, hfirst] at hp
  change 0 < r.weight i * (p.first r).prob P x i e at hi
  rw [hfirst] at hi
  intro hbad
  rcases e with a|b|a
  · simp [check,Action.prob] at hi
  · cases b
    · simp [check,Action.keep] at hp
    · simp [check,Action.prob,hbad] at hi
  · simp [check,Action.prob] at hi

theorem finish_lt (hn : 2 ≤ n) (hL : Fintype.card L ≤ 2*n)
    (hl : l.length = p.length)
    (hw : D.past (p.finish P x r l).data =
      (D.past r.data).extend P x D.blank (D.owner r) (D.reject r) r p l)
    (hr : active X c s n D r)
    (h₁ : p.length = 1) (hfirst : p.first r = check X c s n D r)
    (hp : p.passes r l) :
    rank X c s n D (p.finish P x r l) < rank X c s n D r :=
  (extend_finish P x p l hl hw).rank_lt X c s n hn hL hr
    (check_clean X c s n P x p l (hl.trans h₁) hfirst hp)

theorem passes (hl : l.length = 1) (hfirst : p.first r = check X c s n D r)
    (i : I) (hi : 0 < (p.last P x r l).weight i) (h : ¬ FilterBirth.atNode X c s n D r i) :
    p.passes r l := by
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp hl
  rw [Plan.last_one] at hi
  change 0 < r.weight i * (p.first r).prob P x i e at hi
  rw [hfirst] at hi
  rw [Plan.passes_cons P x, hfirst]
  refine ⟨?_,trivial⟩
  rcases e with a|b|a
  · rfl
  · cases b
    · simp [check,Action.prob,h] at hi
    · rfl
  · rfl

end
end SFM.RestrictionAudit.Guard
