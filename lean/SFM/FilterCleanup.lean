module

public import SFM.FilterTermination

/-!
# Completing an arbitrary retained visit

Starting with any earlier graphs, sweep until the rejection list no
longer changes. This is an actual finite operation with explicit
polynomial fuel. Hidden bits enter only through the events on the prior,
never as an observed bit of the sampled input.
-/

@[expose] public section
namespace SFM.FilterSweep
open Finset Movement Resample Information Budget InformationCost FilterEpoch
open scoped Classical
noncomputable section

variable {L Ω : Type*} [Fintype L] [Fintype Ω] {n : ℕ}

/-- A deliberately loose bound for padding the public history. -/
theorem steps_le (L : Type*) [Fintype L] (hn : 2 ≤ n) (hL : Fintype.card L ≤ 2*n) :
    steps L n ≤ n^13 := by
  have hn' : 0 < n := by omega
  have hl : Fintype.card (Levels n) ≤ 2 * n^3 := by
    simp only [Levels, Fintype.card_fin]
    have h := Nat.log_le_self 2 (n^3)
    have hh := Nat.pow_le_pow_left hn 3
    omega
  have hcap : capacity L ≤ 16 * n^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hL)
      ((Nat.log_le_self 2 (Fintype.card L)).trans hL)).trans_eq (by ring)
  have hs : slots L n ≤ 36 * n^5 := by
    unfold slots
    have he : capacity L + Fintype.card L ≤ 18 * n^2 := by
      have := Nat.pow_le_pow_right hn' (show 1 ≤ (2:ℕ) by decide)
      rw [pow_one] at this
      omega
    exact (Nat.mul_le_mul hl he).trans_eq (by ring)
  have ht : steps L n ≤ 2 * n * (37 * n^5) + 38 * n^5 := by
    have : 0 < n^5 := by positivity
    unfold steps
    rw [Nat.add_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul hL (by omega)) (by omega)
  calc
    _ ≤ 2 * n * (37 * n^5) + 38 * n^5 := ht
    _ ≤ 112 * n^6 := by
      have := Nat.pow_le_pow_right hn' (show 5 ≤ (6:ℕ) by decide)
      nlinarith
    _ ≤ n^7 * n^6 := Nat.mul_le_mul_right _ (le_trans (by decide) (Nat.pow_le_pow_left hn 7))
    _ = _ := by rw [← pow_add]

structure Visit (L Ω : Type*) [Fintype L] (n : ℕ) where
  store : Store L n
  keep : Ω → Prop

variable (X : L → Ω → Bool) (s : Scale) (μ p : Law Ω) (V : Visit L Ω n)

def advance : Visit L Ω n :=
  let D := (sweep X p V.keep μ V.store).next
  ⟨D, shrinkFlag X s V.keep D⟩

theorem after_advance :
    Prepared X s p (advance X s μ p V).keep (advance X s μ p V).store :=
  prepared X s p V.keep _

theorem progress (h : Prepared X s p V.keep V.store) (he : (advance X s μ p V).keep ≠ V.keep) :
    rank (advance X s μ p V).store < rank V.store := decreases h _ he

/-- Only this output invariant is consumed by a later observation. -/
structure Ready : Prop where
  accepted : ∀ x, V.keep x → within X s V.store x
  regular : ∀ i ∈ univ \ V.store.cover, ∀ j ∈ univ \ V.store.cover,
    distance X μ i j ≤ 2 * g X p V.keep i j
  inside : ∀ l, Crossing.Covers V.store.cover (fun i j => g X p V.keep i j ≤ 5 * unit l)
    (V.store.data l).inside
  active : ∀ l, Crossing.Maintained univ V.store.cover (g X p V.keep)
    (unit l) (V.store.data l).outer

theorem done (he : (advance X s μ p V).keep = V.keep) : Ready X s μ p (advance X s μ p V) := by
  let W := sweep X p V.keep μ V.store
  refine ⟨(after_advance X s μ p V).1, ?_, ?_, ?_⟩
  · rw [he]
    exact W.regular
  · rw [he]
    exact W.covers
  · rw [he]
    exact W.active

def run : ℕ → Visit L Ω n
  | 0 => V
  | t+1 => advance X s μ p (run t)

theorem growing (i j : ℕ) (h : i ≤ j) :
    (run X s μ p V i).store.cover ⊆ (run X s μ p V j).store.cover := by
  induction h with
  | refl => exact Subset.refl _
  | step h ih =>
    rw [run]
    exact ih.trans (Sweep.growing (sweep X p _ μ _))

theorem decreasing (i j : ℕ) (h : i ≤ j) (x : Ω) :
    (run X s μ p V j).keep x → (run X s μ p V i).keep x := by
  induction h with
  | refl => exact id
  | step h ih =>
    rw [run]
    exact fun e => ih e.1

theorem termination :
    ∃ t, t < steps L n ∧
      (run X s μ p V (t+1)).keep = (run X s μ p V t).keep := by
  by_contra! hf
  have hr (t : ℕ) (ht : t+1 ≤ steps L n) :
      rank (run X s μ p V (t+1)).store + t ≤ rank (run X s μ p V 1).store := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      have hi := ih (by omega)
      have hh := hf (t+1) (by omega)
      have h := progress X s μ p (run X s μ p V (t+1))
        (after_advance X s μ p (run X s μ p V t)) hh
      rw [run]
      omega
  have h := rank_bound (run X s μ p V 1).store
  have h' := hr (steps L n - 1) (by omega)
  omega

def finish := Nat.find (termination X s μ p V) + 1

theorem finish_le : finish X s μ p V ≤ steps L n :=
  (Nat.find_spec (termination X s μ p V)).1

def cleanup := run X s μ p V (finish X s μ p V)

theorem ready : Ready X s μ p (cleanup X s μ p V) :=
  done X s μ p _ (Nat.find_spec (termination X s μ p V)).2

theorem retained (x : Ω) : (cleanup X s μ p V).keep x → V.keep x :=
  decreasing X s μ p V 0 _ (Nat.zero_le _) x

end
end SFM.FilterSweep
