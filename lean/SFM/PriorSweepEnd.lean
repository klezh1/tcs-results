module

public import SFM.PriorRecord
public import SFM.PriorOrdinaryStop

/-!
# Leaving work after a graph sweep

The graph step can terminate at a solution, expire on a hard limit,
or lead to a paid decision. An expired epoch makes no additional
measurements. In particular, testing the mark limit requires recording
the visit even when no installation is purchased.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}

variable {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
    {E E' : Epoch g ι} {f d : File s G ι C g} {B : Type} [Fintype B]
    {u v : Desk T G ι C} {hu : u.positive} {hn : 2 ≤ n}

variable {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}

namespace Work

variable {A : Task T ι (File s G ι C)}
    {q : Proposal T ι B (File s G ι C) M.observation}
    (w : Work L M π u b E f)
include w

theorem free (h : ¬f.due) : (File.view G ι C).Free u := by
  intro _ _ _ _ e
  cases w.stage.symm.trans e
  exact h

theorem stale (B : Type) [Fintype B]
    (hi : (A.review s π).invariant s π t u)
    (ha : f.registers.aged (target π) (u.rows hu)) :
    HasRoute B M.observation A π M.target u hu := by
  let q : Proposal T ι B (File s G ι C) M.observation :=
    {jump u (.openGround g) with leaving := True}
  have hq : Silent u (.openGround g) q := ⟨rfl,⟨rfl,rfl,rfl⟩,id,fun _ _ => id⟩
  have hn : ¬f.due := fun h => (w.fresh h hu).2 ha
  refine ⟨q,Route.idle (release hi hu w.stage hq) (w.free hn) ⟨id,rfl,id⟩ id ⟨rfl,rfl⟩
    (fun _ _ _ _ => .inr ⟨trivial,g,b,E,f,w.stage,.inr (.inl ha)⟩) ?_⟩
  intro l hl _ _ _ _ e
  cases (hq.update hu hl).stage.symm.trans e

theorem final_sweep (hc : ¬K.continues)
    (hd : Program.Drift s π (File.view G ι C) u hu f)
    (hq : Correct (A.review s π) s π u hu q)
    (h₀ : q.sweeping) (h₁ : q.merging = none) (h₂ : ¬q.first)
    (hz : q.installed = 0 ∧ q.reset = 0)
    (hm : q.marking → (f.registers.visit u.data.past.time (u.rows hu) E).Good (target π) b)
    (hr : Restart (File.records G ι C) π u hu q)
    (hv : ∀ l, q.supports π u l → FilterAccess.Idle (q.finish π u l)) :
    Route A π M.target u hu q := by
  have hh : FilterAccess.Reports (D := File.view G ι C) (u := u) (hu := hu)
      (π := π) (d := f) (q := q) K :=
    ⟨iff_of_true h₀ (K.exited hc).1,h₁.trans (K.exited hc).1.symm,h₂⟩
  refine ⟨hq,⟨fun _ => ⟨hz.1.le,hz.2.le⟩,?_,?_,?_⟩,hr,
    hh.done w.stage hc (fun l hl => .inl (hv l hl)),?_,fun _ h => (h₂ h).elim⟩
  · intro h
    refine ⟨g,b,E,f,w.stage,hm h,?_,?_⟩
    · rw [hz.1]
      apply sum_nonneg
      intro i _
      split
      · exact le_rfl
      · exact Nat.cast_nonneg _
    · rw [hz.2]
      unfold Registers.price
      split <;> norm_num
  · exact fun g _ l hl E d e => (hv l hl g _ E d e).elim
  · exact fun g b _ _ _ l hl E d e => (hv l hl g b E d e).elim
  · intro _ _ _ _ _ h
    cases w.stage.symm.trans h
    exact hd

theorem expire (B : Type) [Fintype B] (hi : (A.review s π).invariant s π t u)
    (hc : ¬K.continues) (hd : Program.Drift s π (File.view G ι C) u hu f)
    (mark : Prop)
    (hm : mark → (f.registers.visit u.data.past.time (u.rows hu) E).Good (target π) b)
    (he : f.registers.breaks (target π) b u.data.past.time (u.rows hu) E mark) :
    HasRoute B M.observation A π M.target u hu := by
  let q : Proposal T ι B (File s G ι C) M.observation :=
    {jump u (.openGround g) with leaving := True, sweeping := True, marking := mark}
  have hq : Silent u (.openGround g) q := ⟨rfl,⟨rfl,rfl,rfl⟩,id,fun _ _ => id⟩
  refine ⟨q,w.final_sweep hc hd (release hi hu w.stage hq) trivial rfl id ⟨rfl,rfl⟩ hm
    (fun _ _ _ _ => .inr ⟨trivial,g,b,E,f,w.stage,.inr he⟩) ?_⟩
  intro l hl _ _ _ _ e
  cases (hq.update hu hl).stage.symm.trans e

theorem finish (B : Type) [Fintype B] (hi : (A.review s π).invariant s π t u)
    (hc : ¬K.continues) (hd : Program.Drift s π (File.view G ι C) u hu f)
    {x : SetAt n} (hx : solution s π u x) :
    HasRoute B M.observation A π M.target u hu := by
  let q : Proposal T ι B (File s G ι C) M.observation :=
    {jump u (.answer x) with sweeping := True}
  have hq : Silent u (.answer x) q := ⟨rfl,⟨rfl,rfl,rfl⟩,id,fun _ _ => id⟩
  have hb : ¬begins u := by simp [begins,w.stage]
  refine ⟨q,w.final_sweep hc hd (hq.return_set hi hu hb hx) trivial rfl id ⟨rfl,rfl⟩
    (fun h => (show False from h).elim) (Restart.terminal ?_) ?_⟩
  · intro l hl
    simp only [stopped,(hq.update hu hl).stage]
  · intro l hl _ _ _ _ e
    cases (hq.update hu hl).stage.symm.trans e

end Work
end
end SFM.Prior.Control
