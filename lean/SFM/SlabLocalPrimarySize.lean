module

public import SFM.SlabLocalPrimary
public import SFM.LiveProgressSize

/-!
# Size of the list of directions

A direction is encoded by two primary slots. Its original bank level
occupies the first and its local threshold level occupies the second.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset
open Finset CenterUpdate BaseField BaseField.Windows
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {s : Budget.Scale} {d n : ℕ}

def directionSlots (v : Direction (Fintype.card V) d) : Core V d × Core V d :=
  (some (v.1,v.2.1),some (⟨v.2.2.val,v.2.2.isLt.trans_le (Nat.succ_le_of_lt v.1.isLt)⟩,v.2.1))

theorem directionSlots_injective : Function.Injective (directionSlots (V := V) (d := d)) := by
  rintro ⟨i,a,j⟩ ⟨i',a',j'⟩ h
  have hx : (i,a) = (i',a') := Option.some.inj (congrArg Prod.fst h)
  cases hx
  have he : j.val = j'.val :=
    congrArg (fun p : Fin (d+1) × RampSlot (Fintype.card V) => p.1.val)
      (Option.some.inj (congrArg Prod.snd h))
  rw [Fin.ext he]

theorem Room.directions (h : Room s V d) :
    2 * (Fintype.card (Direction (Fintype.card V) d) : ℝ) ≤ s.p 1 := by
  have he := Fintype.card_le_of_injective _ (directionSlots_injective (V := V) (d := d))
  rw [Fintype.card_prod,← sq] at he
  have hx := Nat.cast_le (α := ℝ) |>.mpr he
  rw [Nat.cast_pow] at hx
  have hp : 1 ≤ (Fintype.card (Core V d) : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  linarith only [h.primary,hx,pow_le_pow_right₀ hp (by decide : 2 ≤ 3),
    Nat.cast_nonneg (α := ℝ) (Fintype.card (Direction (Fintype.card V) d))]

theorem Room.direction_count (h : Room s V d) (hn : s.n = n) :
    Fintype.card (Direction (Fintype.card V) d) ≤ n := by
  have he := h.directions.trans ((s.mono (by decide : (1:ℤ) ≤ 32000000)).trans_eq
    (s.unit.trans hn))
  apply (Nat.cast_le (α := ℝ)).mp
  linarith only [he,Nat.cast_nonneg (α := ℝ) (Fintype.card (Direction (Fintype.card V) d))]

theorem Design.mesh_directions {Ω σ κ : Type} [Fintype Ω] [Fintype κ] [Fintype σ]
    [DecidableEq V] {H : Current s V Ω σ κ} {k : κ} (R : Design H k n d) :
    Fintype.card (Direction (Fintype.card V) d) ≤ n :=
  R.room.direction_count R.size

end
end SFM.LiveProgress.Reset

namespace SFM.InformationCost.Large
open BaseField.Windows

theorem mesh_directions {s : Budget.Scale} {n d : ℕ} {V : Type} [Fintype V]
    (h : Large s n) (hm : Fintype.card V ≤ n+2) (hd : Repair.Dyadic.Good s d) :
    Fintype.card (Direction (Fintype.card V) d) ≤ n :=
  (h.room hm hd).direction_count h.actual

end SFM.InformationCost.Large
