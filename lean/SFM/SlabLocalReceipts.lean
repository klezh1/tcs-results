module

public import SFM.SlabLocalCutPersist
public import SFM.SlabLocalListed
public import SFM.LiveProgressController

/-!
# Reading the sparse receipts from the actual station

At a paid center only the sparse program's own addresses remain to be
checked. The complete local endpoint list, birth rows, chronological
records and numerical coefficient limits follow from the station and
the fixed stock of observations.
-/

@[expose] public section
namespace SFM.FiniteMenu.Global.Sized

variable {n : ℕ} {M : Global n} (h : M.Sized)
include h

theorem receipt_windows (hn : 2 ≤ n) : n^2 + 1 ≤ M.bound := by
  have hp : 2 ≤ n^2 := hn.trans (Nat.le_self_pow (by decide) _)
  refine le_trans ?_ ((Nat.pow_le_pow_right (by omega : 0 < n)
    (by decide : 3 ≤ 64)).trans h.big)
  rw [pow_succ]
  exact (by omega : n^2+1 ≤ n^2*2).trans (Nat.mul_le_mul_left _ hn)

theorem receipt_depth (hn : 2 ≤ n) : 2 ^ (2 * Nat.clog 2 (n^2) + 3) ≤ M.bound := by
  have hp : 1 < n^2 := hn.trans (Nat.le_self_pow (by decide) _)
  have hc : 2 ^ Nat.clog 2 (n^2) ≤ 2 * n^2 := by
    have he := Nat.pow_pred_clog_lt_self 2 hp
    have hx := Nat.clog_pos (by decide : 1 < 2) hp
    have h' := Nat.mul_le_mul_left 2 he.le
    have eq : (Nat.clog 2 (n^2)).pred + 1 = Nat.clog 2 (n^2) := Nat.succ_pred_eq_of_pos hx
    rwa [← pow_succ',eq] at h'
  rw [pow_add,Nat.mul_comm 2 (Nat.clog _ _),pow_mul]
  calc
    _ ≤ (2 * n^2)^2 * 2^3 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
    _ = 2^5 * n^4 := by ring
    _ ≤ n^5 * n^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _)
    _ ≤ M.bound := by
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by omega) (by decide : 5+4 ≤ 64)).trans h.big

end SFM.FiniteMenu.Global.Sized

namespace SFM.Prior.Control.Station
open Finset Budget RestrictionAudit LiveProgress.Reset
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T b t d : ℕ} {ι : Type} [Fintype ι] {s : Scale} {G : Grid s n}
    {C : Ground n → Type} {g : Ground n}
    {π : Input n ι} {u : Desk T G ι C} {M : FiniteMenu.Global n}
    {E : Epoch g ι} {f : File s G ι C g} {hu : u.positive} {hn : 2 ≤ n}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    {L : Inventory T G ι C} (R : Station L M π hn t u hu b E f K)
    {k : R.center.birth.SlotIndex}
    (D : Design R.center.anchor.screen.current k n d)
    (Y : D.Plans R.center.projection.active)

theorem receipts (hM : M.Sized) (hc : R.center.cuts ⊆ u.paid.toFinset)
    (hp : D.Paid R.center.projection.active Y E.restriction.labels u.paid) :
    Receipts M π.sample u hu E D R.center.projection.active Y :=
  ⟨R.now,R.registered,R.center.stable,R.center.complete_paid R.work.checked hc,
    hM.receipt_windows hn,hM.receipt_depth hn,hp⟩

end
end SFM.Prior.Control.Station
