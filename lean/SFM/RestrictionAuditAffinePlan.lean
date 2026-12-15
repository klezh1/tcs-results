module

public import SFM.RestrictionAuditAffineSigns
public import SFM.PriorOracleBound

/-!
# Explicit finite branching for value-oracle trees

A deterministic plan has a finite table at every query. The table is
indexed solely by signs from a fixed finite list of rational affine
forms. Its interpretation remembers the paid answers, including any
repeated address, and takes one table step per oracle call.
-/

@[expose] public section
namespace SFM.ValueTree.Affine
open Finset Kernels FiniteMenu
open scoped Classical
noncomputable section

variable {Q Y I J : Type} {d : ℕ} (F : Finset (Form Q))

abbrev Plan (F : Finset (Form Q)) (Y : Type) (d : ℕ) := Transfer.Plan Q (Menu.Signs ↥F) Y d

theorem finite [Finite Q] [Finite Y] : Finite (Plan F Y d) := Kernels.plan_finite

variable [Fintype Q] [DecidableEq Q]

def read (h : List Q) (seen : Q → ℝ) : {d : ℕ} → Plan F Y d → ValueTree Q Y d
  | _, .output y => .leaf y
  | _, .query q next => .ask q fun r =>
    let z := Function.update seen q r
    read (q :: h) z (next (observe F z (q :: h)))

def tree (p : Plan F Y d) := read F [] (fun _ => 0) p

variable [Fintype I] [Fintype J] (M : Menu Q I J) (N : ℕ)

def compile (h : List Q) : {d : ℕ} →
    Transfer.Plan Q (Menu.Full I J N) Y d → Plan (stock M N) Y d
  | _, .output y => .output y
  | _, .query q next => .query q fun a =>
    compile (q :: h) (next (decode M N (q :: h) a))

theorem read_compile (h : List Q) (seen : Q → ℝ) (p : Transfer.Plan Q (Menu.Full I J N) Y d) :
    read (stock M N) h seen (compile M N h p) = build M N h seen p := by
  induction p generalizing h seen with
  | output => rfl
  | query q next ih =>
    rw [compile,read,build]
    congr 1
    funext r
    simp only [decode_observe]
    exact ih _ _ _

theorem same_tree (p : Transfer.Plan Q (Menu.Full I J N) Y d) :
    tree (stock M N) (compile M N [] p) = ofPlan M N p :=
  read_compile M N _ _ _

theorem same_list (L : List (Transfer.Plan Q (Menu.Full I J N) Y d)) :
    (L.map (compile M N [])).map (tree (stock M N)) = L.map (ofPlan M N) := by
  rw [List.map_map]
  exact List.map_congr_left fun p _ => same_tree M N p

end
end SFM.ValueTree.Affine
