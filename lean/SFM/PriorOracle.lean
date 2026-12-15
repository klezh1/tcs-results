module

public import SFM.FiniteMenuPadding
public import SFM.Transfer

/-!
# A value oracle, one call at a time

The query node below receives a single real number. It has no access to
the rest of the table. A tree obtained from an affine plan remembers the
paid entries in a table initially set to zero. Repeated addresses still
count as queries. A list of trees of power-of-two length represents a
fixed number of independent fair bits.
-/

@[expose] public section
namespace SFM
open Finset Kernels
open scoped Classical
noncomputable section

inductive ValueTree (Q Y : Type) : ℕ → Type
  | leaf {d} (y : Y) : ValueTree Q Y d
  | ask {d} (q : Q) (next : ℝ → ValueTree Q Y d) : ValueTree Q Y (d+1)

namespace ValueTree
variable {Q Y I J : Type} {d : ℕ}

def run (x : Q → ℝ) : {d : ℕ} → ValueTree Q Y d → ℕ × Y
  | _, .leaf y => (0,y)
  | _, .ask q next =>
    let z := run x (next (x q))
    (z.1 + 1,z.2)

theorem depth (x : Q → ℝ) (v : ValueTree Q Y d) : (run x v).1 ≤ d := by
  induction v with
  | leaf => exact Nat.zero_le _
  | ask q _ ih => exact Nat.succ_le_succ (ih (x q))

variable [DecidableEq Q] [Fintype Q] (M : Menu Q I J) (N : ℕ)

def build (h : List Q) (seen : Q → ℝ) :
    {d : ℕ} → Transfer.Plan Q (Menu.Full I J N) Y d → ValueTree Q Y d
  | _, .output y => .leaf y
  | _, .query q next => .ask q fun r =>
    let z := Function.update seen q r
    build (q :: h) z (next (M.reply N z (q :: h)))

theorem replay (x : Q → ℝ) (p : Transfer.Plan Q (Menu.Full I J N) Y d)
    (h : List Q) (seen : Q → ℝ) (he : ∀ q ∈ h, seen q = x q) :
    (run x (build M N h seen p)).2 = Transfer.run (M.paidReply N) x h p := by
  induction p generalizing h seen with
  | output => rfl
  | query q next ih =>
    let z := Function.update seen q (x q)
    have hz : ∀ a ∈ q :: h, z a = x a := by
      intro a ha
      by_cases e : a = q
      · simp [z,e]
      · rw [show z a = seen a from Function.update_of_ne e _ _]
        exact he a ((List.mem_cons.mp ha).resolve_left e)
    have hr : M.reply N z (q :: h) = M.paidReply N x (q :: h) :=
      (M.reply_congr N hz).trans (M.paidReply_eq N x _).symm
    simp only [build,run,Transfer.run]
    change (run x (build M N (q :: h) z (next (M.reply N z (q :: h))))).2 = _
    rw [hr]
    exact ih _ _ _ hz

def ofPlan (p : Transfer.Plan Q (Menu.Full I J N) Y d) :=
  build M N [] (fun _ => 0) p

theorem agrees (x : Q → ℝ) (p : Transfer.Plan Q (Menu.Full I J N) Y d) :
    (run x (ofPlan M N p)).2 = Transfer.run (M.paidReply N) x [] p :=
  replay M N x p _ _ (fun _ h => by cases h)

end ValueTree

end
end SFM
