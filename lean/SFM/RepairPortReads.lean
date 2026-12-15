module

public import SFM.RepairPort

/-!
# Invariance of a pilot's exact query stream

The four reads of every pass commute with projection from the canonical
alphabet, including their order and multiplicities.
-/

@[expose] public section
namespace SFM.Repair.Port

open Finset BaseField Interleave PriceTransport PriceTransport.Pass FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {B α ι : Type} (L : Port B α ι) [DecidableEq α]
  (I : Instruction B B) (t : ℝ) (k : ℕ)

theorem front_map :
    front [(L.push I).old] (((L.push I).pilot t).mask k) =
      (front [I.old] ((I.pilot t).mask k)).map L.e := by
  simp only [front,List.flatten_cons,List.flatten_nil,List.append_nil]
  exact L.filter_map I.old (L.pilot_mask I t k)

theorem back_map :
    back [(L.push I).old] (((L.push I).pilot t).mask k) =
      (back [I.old] ((I.pilot t).mask k)).map L.e := by
  simp only [back,List.flatten_cons,List.flatten_nil,List.append_nil]
  exact L.filter_map I.old
    (fun i => congrArg Bool.not (L.pilot_mask I t k i))

variable [DecidableEq B]

theorem corners :
    ((L.push I).pilot t).corners L.atom (L.push I).pre (L.push I).old k =
      ((I.pilot t).corners atOne I.pre I.old k).map L.side := by
  simp only [Pilot.corners,front_map,back_map,List.map_cons,List.map_nil,side_cover]
  rfl

theorem reads :
    (L.push I).reads L.atom t = (I.reads atOne t).map L.side := by
  have hp (l : List ℕ) :
      l.flatMap (((L.push I).pilot t).corners L.atom (L.push I).pre (L.push I).old) =
        (l.flatMap ((I.pilot t).corners atOne I.pre I.old)).map L.side := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.flatMap_cons,List.flatMap_cons,List.map_append,L.corners,ih]
  exact hp (List.range (I.pilot t).len)

theorem physical {n : ℕ} (proj : Finset α → Addr n) :
    (L.push I).physical L.atom proj t = I.physical atOne (proj ∘ L.side) t := by
  rw [Instruction.physical,L.reads,List.map_map]
  rfl

end
end SFM.Repair.Port
