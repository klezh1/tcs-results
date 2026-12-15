module

public import SFM.SlabLocalCutSet
public import SFM.PriorStation

/-!
# Price of restoring the threshold list at a station

An initial installation pays for occupied positions. At a reset only
thresholds crossed by exposed labels can be new. Without a reset even
a changed temporary quotient reuses the entire physical list.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget RestrictionAudit
open CenterUpdate.Host.Epoch (Projection mesh)
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T b t : ℕ} {ι : Type} [Fintype ι] {s : Scale} {G : Grid s n}
    {C : Ground n → Type} {g : Ground n}
    {π : Input n ι} {u v : Desk T G ι C} {M : FiniteMenu.Global n}
    {E : Epoch g ι} {f d : File s G ι C g} {hu : u.positive} {hn : 2 ≤ n}

namespace Center
variable (P : Center π u hu b E f)

def cutReads := Repair.fresh u.paid P.cuts

theorem reads_pay {l : List (SetAt n)} (hl : P.cutReads ⊆ l) (hp : u.paid ⊆ l) :
    P.cuts ⊆ l.toFinset := by
  intro U hU
  apply List.mem_toFinset.mpr
  by_cases he : U ∈ u.paid
  · exact hp he
  exact hl (Repair.mem_fresh.mpr ⟨hU,he⟩)

theorem unchanged_cuts (h : f.CutsPaid π b u)
    (hr : ¬ f.registers.reset (target π) b u.data.past.time (u.rows hu) E) :
    P.cuts ⊆ u.paid.toFinset := by
  rw [cuts,P.anchor.position]
  exact h _ (P.anchor.quiet hr) P.anchor.good

theorem unchanged_reads (h : f.CutsPaid π b u)
    (hr : ¬ f.registers.reset (target π) b u.data.past.time (u.rows hu) E) :
    P.cutReads = [] := by
  rw [cutReads,List.length_eq_zero_iff.symm,Repair.fresh_length,
    sdiff_eq_empty_iff_subset.mpr (P.unchanged_cuts h hr),card_empty]

end Center

private theorem margin {a c : ℤ} (s : Scale) (h : a + 3 < c) :
    8194 * s.p a ≤ s.p c / 64 := by
  linarith only [s.nn a, s.step_le (show a < a+1 by omega),
    s.step_le (show a+1 < a+2 by omega),s.step_le (show a+2 < a+3 by omega),s.step_le h]

namespace Station
variable {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    (R : Station L M π hn t u hu b E f K)

theorem mark_bound :
    (((f.registers.visit u.data.past.time (u.rows hu) E).next (target π) b
      R.center.checked).old.card : ℝ) ≤ s.p 2240000 := by
  have h := R.marks
  rw [MemoryAt.marks_eq _ _ _ R.center.checked] at h
  exact h

theorem initial_cuts :
    (R.center.cutReads.length : ℝ) ≤ s.p 31999937 / 64 := by
  have hh : R.center.cutReads.length ≤
      (univ.image R.center.anchor.screen.position).card + 1 :=
    Repair.cuts_init (expand g.labels ∅) (Projection.blocks g.labels)
      (Repair.Dyadic.size (mesh s)) (cutLayout (g := g) R.center.anchor.screen.position) u.paid
  refine le_trans (Nat.cast_le.mpr hh) (le_trans ?_ (margin (a := 31999680) s (by decide)))
  rw [Nat.cast_add,Nat.cast_one]
  have h₁ : 1 ≤ s.p 31999680 := s.pzero.symm.trans_le (s.mono (by decide))
  linarith only [h₁,R.center.anchor.screen.sites_bound R.mark_bound]

theorem repaired_cuts (h : f.CutsPaid π b u)
    {W : MemoryAt s G ι g} (hw : f.registers.watch = some W) :
    (R.center.cutReads.length : ℝ) ≤ s.p 18370000 / 64 := by
  let P := R.center.anchor
  let x := cutLayout (g := g) (W.initial (target π) b (R.center.ready.previous W hw).1).position
  let y := cutLayout (g := g) P.screen.position
  obtain ⟨a,d,hm⟩ := P.motion R.center.ready hw (x := x) (y := y)
    (a := 0) (b₀ := 0) (c := 0) (d := 0) rfl rfl (fun _ _ => rfl)
  have hq : R.center.cutReads.length ≤ P.screen.moved.card * (Repair.jumpCap s + 1) :=
    (Repair.fresh_bound (h W hw (R.center.ready.previous W hw).1)).trans
      ((card_le_card (Repair.cuts_subset (expand g.labels ∅) (Projection.blocks g.labels)
        (Repair.Dyadic.size (mesh s)) hm.fixed)).trans
        (card_image_le.trans (Repair.trace_card_le hm.step)))
  have hc := Nat.cast_le (α := ℝ) |>.mpr hq
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hc
  refine hc.trans ((mul_le_mul (P.screen.moved_bound R.mark_bound)
    (Repair.jump_price s (P := 8194) le_rfl) (by positivity) (s.nn _)).trans ?_)
  rw [Nat.cast_ofNat,mul_left_comm,s.mul]
  exact margin s (by decide)

end Station
end
end SFM.Prior.Control
