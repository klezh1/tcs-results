module

public import SFM.InformationCostEpochClock
public import SFM.InformationCostArchive
public import SFM.EpochCountsSchedule

/-!
# Obtaining the matching schedule from a macro controller

The epoch tag, roster and end conditions are evaluated on the current
public boundary. Intermediate letters of a committed batch continue to
contribute comparison records but cannot trigger a matching check.
-/

@[expose] public section
namespace SFM.InformationCost.Macro
open Finset Prior Information
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ L ε : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] [Fintype R]
    (P : Kernels.Problem Ω Code Q A R Y S) (M : Macro ι Q R Y B σ τ S)
    (π : Kernels.Law Ω ι) (z : σ) (T : ℕ)

def readAt {α : Type*} (idle : α) (f : State ι Q σ → α)
    (t : ℕ) (a : Point ι R B T) :=
  let u := M.node P π z T t a
  match u.data with
  | .ready d => f (repack u d)
  | .busy _ => idle

theorem read_known {α : Type*} (idle : α) (f : State ι Q σ → α)
    (t : ℕ) (a b : Point ι R B T)
    (he : (M.history P π z T).info t a = (M.history P π z T).info t b) :
    M.readAt P π z T idle f t a = M.readAt P π z T idle f t b := by
  have hh : M.node P π z T t a = M.node P π z T t b := congrArg (M.here P π z) he
  rw [readAt,readAt,hh]

variable (tag : State ι Q σ → Option ε) (close : State ι Q σ → Prop)

def clock : EpochClock (M.history P π z T) ε where
  slot := M.readAt P π z T none tag
  close := M.readAt P π z T False close
  slot_known := M.read_known P π z T none tag
  close_known t a b he := iff_of_eq (M.read_known P π z T False close t a b he)

def schedule (roster : State ι Q σ → Finset L) (check : State ι Q σ → Prop) :
    EpochCounts.Schedule (M.history P π z T) L ε T where
  born := (M.clock P π z T tag close).entry T
  finish := (M.clock P π z T tag close).exit T
  intervals := (M.clock P π z T tag close).intervals T
  active e a := M.readAt P π z T ∅ roster (((M.clock P π z T tag close).entry T e).time a) a
  public_labels e a b he := by
    let u := (M.clock P π z T tag close).entry T e
    have ht : u.time a = u.time b := congrArg Prod.fst he
    rw [ht]
    exact M.read_known P π z T ∅ roster _ _ _ (u.view_sound he)
  check := M.readAt P π z T False check
  public_check t a b he := iff_of_eq (M.read_known P π z T False check t a b he)

theorem live_tag (D : Source ι Q σ (Option ε)) (hd : D.blank = none)
    (a : Point ι R B T) (t : ℕ) :
    (M.clock P π z T D.owner close).slot t a = (D.log P M π z).epoch a t := by
  change M.readAt P π z T none D.owner t a = D.tag (M.node P π z T t a)
  unfold readAt Source.tag
  dsimp only
  cases (M.node P π z T t a).data <;> simp [hd]

theorem removal_started (D : Source ι Q σ (Option ε)) (hd : D.blank = none)
    (e : ε) (a : Point ι R B T)
    (he : (D.log P M π z).erase (some e) a ≠ none) :
    (M.clock P π z T D.owner close).begun T e a := by
  obtain ⟨t,ht,hr,_⟩ := ((D.log P M π z).occurs _ a).mp he
  exact ((M.clock P π z T D.owner close).begun_iff T e a).mpr
    ⟨t,ht,(M.live_tag P π z T close D hd a t).trans hr⟩

end
end SFM.InformationCost.Macro
