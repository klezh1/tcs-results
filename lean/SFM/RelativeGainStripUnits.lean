module

public import SFM.PriorPart
public import SFM.RelativeGainSlotScale

/-!
# Counts used by the two sparse invoices

The common record carries no new support. A fresh sparse trial pays
only for newly installed labels, except on a geometric reset.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)


namespace Station

def commonUnits (π : Input n ι) (u : Desk T G ι C) (hu : u.positive) (b : ℕ)
    (E : Epoch g ι) (f : File s G ι C g) : ℝ :=
  s.p 24277590 * f.registers.price (target π) b u.data.past.time (u.rows hu) E

def changedUnits (π : Input n ι) (u : Desk T G ι C) (hu : u.positive) (b : ℕ)
    (E : Epoch g ι) (f : File s G ι C g) : ℝ :=
  f.registers.installed (target π) b u.data.past.time (u.rows hu) E +
    commonUnits π u hu b E f

variable (π : Input n ι) (u : Desk T G ι C) (hu : u.positive) (b : ℕ)
  (E : Epoch g ι) (f : File s G ι C g)

theorem commonUnits_nn : 0 ≤ commonUnits π u hu b E f := by
  unfold commonUnits
  refine mul_nonneg (s.nn _) ?_
  rw [Registers.price]
  split <;> norm_num

theorem common_le_changed : commonUnits π u hu b E f ≤ changedUnits π u hu b E f := by
  refine le_add_of_nonneg_left ?_
  rw [Registers.installed,MemoryAt.installed]
  exact sum_nonneg fun _ _ => by split <;> simp

theorem changedUnits_nn : 0 ≤ changedUnits π u hu b E f :=
  (commonUnits_nn π u hu b E f).trans (common_le_changed π u hu b E f)

end Station

namespace MemoryAt
variable (A : MemoryAt s G ι g) (X : ι → SetAt n) (b : ℕ) (last : Option (MemoryAt s G ι g))

theorem piece_charge (w : Position G g) (hl : G.radius w.1 ≤ s.p (-960000))
    (he : A.piece X b w ≠ prior X b last w) :
    ((A.piece X b w).card:ℝ) ≤ A.installed X b last := by
  rw [installed]
  have hw : w ∈ univ.filter (fun v : Position G g => G.radius v.1 ≤ s.p (-960000)) :=
    mem_filter.mpr ⟨mem_univ _,hl⟩
  exact le_trans (le_of_eq (ite_eq_right he).symm)
    (single_le_sum (f := fun v => if A.piece X b v = prior X b last v
      then (0:ℝ) else (A.piece X b v).card) (fun _ _ => by split <;> simp) hw)

theorem View.piece_bound {W : MemoryAt s G ι g} (P : View X b A W)
    (w : Position G g) (hc : s.p (-11000000) ≤ G.radius w.1) :
    ((A.piece X b w).card:ℝ) ≤ s.p 24277590 := by
  refine le_trans (b := s.p 21999984) ?_ (s.mono (by decide))
  apply le_of_mul_le_mul_left _ (mul_pos (s.positive 16) (pow_pos (s.positive (-11000000)) 2))
  conv_rhs =>
    rw [sq,s.mul (-11000000),s.mul,s.mul,
      show (16:ℤ) + (-11000000 + -11000000) + 21999984 = 0 by decide,s.pzero]
  have hsub : A.piece X b w ⊆ (A.stack X b).support w.1 A.t :=
    (A.stack X b).inside _ _ _ _
  exact (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (s.nn _) hc 2) (s.nn _)) (Nat.cast_le.mpr (card_le_card hsub))
    (Nat.cast_nonneg _) (mul_nonneg (s.nn _) (sq_nonneg _))).trans (P.ready.live.live w.1)

end MemoryAt
end
end SFM.Prior.Control
