module

public import SFM.PriorOracle

/-!
# The distribution of value-query trees

An occurrence of a tree, including a duplicate, has probability the
reciprocal of the list length. The number of fair bits and the list are
chosen before the submodular function. No conditioning on a successful
execution appears in either the call cap or the probability bound.
-/

@[expose] public section
namespace SFM
open Finset Kernels
open scoped Classical
noncomputable section

namespace ValueTree
variable {α : Type} [DecidableEq α] {d : ℕ}

abbrev Solver (α : Type) (d : ℕ) := ValueTree (Finset α) (Finset α) d

def hits (L : List (Solver α d)) (x : Finset α → ℝ) :=
  (L.map fun t => if IsMinimizer x (run x t).2 then (1 : ℕ) else 0).sum

def success (L : List (Solver α d)) (x : Finset α → ℝ) : ℝ :=
  (hits L x : ℝ) / L.length

/-- One dyadic distribution on query trees against all real inputs. -/
def Solves (α : Type) [DecidableEq α] (d : ℕ) : Prop :=
  ∃ (b : ℕ) (L : List (Solver α d)), L.length = 2^b ∧
    (∀ t ∈ L, ∀ x, (run x t).1 ≤ d) ∧
    ∀ x : Finset α → ℝ, IsSubmodular x → (2 : ℝ) / 3 ≤ success L x

variable {I J : Type} [Fintype α] (M : Menu (Finset α) I J) (k : ℕ)
    (L : List (Transfer.Plan (Finset α) (Menu.Full I J (2^k)) (Finset α) d))

theorem partition (x : {f : Finset α → ℝ // IsSubmodular f}) :
    hits (L.map (ofPlan M (2^k))) x.val +
      Transfer.misses (fun t (y : {f : Finset α → ℝ // IsSubmodular f}) =>
        IsMinimizer y.val (Transfer.run (M.paidReply (2^k)) y.val [] t)) L x = L.length := by
  induction L with
  | nil => simp [hits,Transfer.misses]
  | cons p L ih =>
    simp only [hits,Transfer.misses,Transfer.loss,List.map_cons,List.sum_cons,List.length_cons,
      agrees] at ih ⊢
    split <;> omega

theorem of_bayes [Finite I] [Finite J] {H : ℕ}
    (hb : Bayes (M.exactProblem IsSubmodular) d H) : Solves α d := by
  obtain ⟨k,b,L,_,hl,hx⟩ := sfm_transfer M hb
  refine ⟨b,L.map (ofPlan M (2^k)),(List.length_map _).trans hl,fun t _ x => depth x t,?_⟩
  intro f hf
  let x : {f : Finset α → ℝ // IsSubmodular f} := ⟨f,hf⟩
  have hd := partition M k L x
  have he := hx x
  have h : 2 * L.length ≤ 3 * hits (L.map (ofPlan M (2^k))) f := by
    change 2 * L.length ≤ 3 * hits (L.map (ofPlan M (2^k))) x.val
    omega
  have hp : (0 : ℝ) < L.length := Nat.cast_pos.mpr (by rw [hl]; exact pow_pos (by decide) _)
  rw [success,List.length_map,le_div_iff₀ hp]
  have ha : (2 : ℝ) * L.length ≤ 3 * hits (L.map (ofPlan M (2^k))) f := by exact_mod_cast h
  linarith only [ha]

end ValueTree
end
end SFM
