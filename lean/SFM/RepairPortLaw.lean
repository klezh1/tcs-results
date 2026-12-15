module

public import SFM.RepairPortReads
public import SFM.RepairPortLedger

/-!
# The measured and reference bills commute with local projection

The pushed instruction preserves both costs with arbitrary table
offsets. The same identities hold for lists and for phases stored
under the canonical endpoint-independent key.
-/

@[expose] public section
namespace SFM.Repair.Port

open Finset BaseField Interleave PriceTransport PriceTransport.Pass
open scoped Classical
noncomputable section

variable {B α ι : Type} (L : Port B α ι) [DecidableEq α] [DecidableEq B]
  (I : Instruction B B) (f : Finset α → ℝ) (t : ℝ) (b : ℝ)

theorem volume (k : ℕ) :
    Pass.volume L.atom (L.push I).pre [(L.push I).old] (((L.push I).pilot t).mask k) f =
      Pass.volume atOne I.pre [I.old] ((I.pilot t).mask k) (fun U => f (L.side U) - b) := by
  simp only [Pass.volume,front_map,back_map,mass,side_cover]
  rw [show (L.push I).pre = L.side I.pre from rfl]
  ring

theorem cost_offset :
    (L.push I).cost L.atom f t = I.cost atOne (fun U => f (L.side U) - b) t := by
  simp only [Instruction.cost,Pilot.cap]
  refine congrArg (2 * ·) (sum_congr rfl ?_)
  intro k _
  rw [L.volume I f t b k]
  rfl

theorem quotient_map {X : Type} [DecidableEq X] (tile : B → X) (P : Finset B)
    (u : List B) :
    PriceTransport.quotient L.atom (L.side P) (u.map L.e) (tile ∘ L.r) f =
      PriceTransport.quotient atOne P u tile (fun U => f (L.side U) - b) := by
  funext S
  have hh : ∀ i, decide ((tile ∘ L.r) (L.e i) ∈ S) = decide (tile i ∈ S) := by
    intro i
    simp only [Function.comp_apply,L.left i]
  simp only [PriceTransport.quotient,PriceTransport.expand,L.filter_map u
    (f := fun i => decide ((tile ∘ L.r) i ∈ S)) (g := fun i => decide (tile i ∈ S)) hh,side_cover]
  ring

theorem target_offset :
    (L.push I).target L.atom f = I.target atOne (fun U => f (L.side U) - b) := by
  change 8 * (I.passes : ℝ) * diameter I.distance
    (PriceTransport.quotient L.atom (L.side I.pre) (I.old.map L.e) (I.tile ∘ L.r) f) = _
  rw [L.quotient_map f b I.tile]
  rfl

theorem cost : (L.push I).cost L.atom f t = I.cost atOne (f ∘ L.side) t := by
  simpa only [sub_zero,Function.comp_def] using L.cost_offset I f t 0

theorem target : (L.push I).target L.atom f = I.target atOne (f ∘ L.side) := by
  simpa only [sub_zero,Function.comp_def] using L.target_offset I f 0

theorem bill (a : List (Instruction B B)) :
    BaseField.bill L.atom f (a.map L.push) = BaseField.bill atOne (f ∘ L.side) a := by
  simp only [BaseField.bill,List.map_map,Function.comp_def,L.target]

theorem measuredBill (τ : Instruction α ι → ℝ) (a : List (Instruction B B)) :
    BaseField.measuredBill L.atom f τ (a.map L.push) =
      BaseField.measuredBill atOne (f ∘ L.side) (τ ∘ L.push) a := by
  simp only [BaseField.measuredBill,List.map_map,Function.comp_def,L.cost]

theorem measuredStored (τ : Instruction α ι → ℝ) (a : List (Instruction B B)) :
    BaseField.measuredBill L.atom f (stored τ) (a.map L.push) =
      BaseField.measuredBill atOne (f ∘ L.side) (stored (stored τ ∘ L.push)) a := by
  rw [L.measuredBill]
  have he : stored (stored τ ∘ L.push) = stored τ ∘ L.push := by
    funext I
    simp only [stored,Function.comp_apply,L.anchor]
  rw [he]

end
end SFM.Repair.Port
