module

public import SFM.EpochCountsPosting
public import SFM.InformationCostWatch

/-!
# The public clock of proposal resets

We index a watch by the time of the visit that stores its first row.
The next reset closes this watch. An empty watch ends at the horizon.
Only the current state is inspected, including its previous watch.
-/

@[expose] public section
namespace SFM.Prior.Control.Program
open Finset Budget Movement Resample RestrictionAudit InformationCost Information
open Ticks.History (matchingFactor)
open EpochCounts (Grid Slot decks)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
  {H : Ground n → Type} {s : Scale} {D : Grid s n} {ρ : Access D ι H}
  {M : Kernels.Menu (SetAt n) I J}
  {F : Program T ι B H M} {A : Review T ι H} {W : Task T ι H} {π : Input n ι}
  {a : Point ι (Reply I) B T} {t j k : ℕ} {u : Node T ι H}
  {g : Ground n} {b : ℕ} {E : Epoch g ι} {d : H g}

def updating (F : Program T ι B H M) (π : Input n ι) (ρ : Access D ι H)
    (u : Node T ι H) : Prop :=
  (F u).marking ∧ ∃ hu : u.positive, ∃ g b E d, u.data.stage = .work g b E d ∧
    (ρ g d).reset (target π) b u.data.past.time (u.rows hu) E

omit [Fintype ι] in
def epochDate (u : Node T ι H) : ℕ :=
  match u.data.stage with
  | .work _ b _ _ => b
  | _ => 0

def watches (F : Program T ι B H M) (π : Input n ι) (ρ : Access D ι H) :
    EpochClock (F.paths π) (Tag T) where
  slot t a := if (F.run π).readAt (P M) π (blank T ι H) T False (F.updating π ρ) t a
    then some (tag T t) else none
  close _ _ := False
  slot_known t a b he := by rw [(F.run π).read_known _ _ _ T _ _ t a b he]
  close_known _ _ _ _ := Iff.rfl

def watchBirth (F : Program T ι B H M) (π : Input n ι) (ρ : Access D ι H)
    (e : Tag T) (a : Point ι (Reply I) B T) :=
  (F.run π).readAt (P M) π (blank T ι H) T 0 epochDate
    (((F.watches π ρ).entry T e).time a) a

theorem watch_known (F : Program T ι B H M) (π : Input n ι) (ρ : Access D ι H)
    (e : Tag T) (a x : Point ι (Reply I) B T)
    (h : ((F.watches π ρ).entry T e).view x = ((F.watches π ρ).entry T e).view a) :
    F.watchBirth π ρ e x = F.watchBirth π ρ e a := by
  let u := (F.watches π ρ).entry T e
  have ht : u.time x = u.time a := congrArg Prod.fst h
  unfold watchBirth
  rw [show ((F.watches π ρ).entry T e).time x = u.time a from ht]
  exact (F.run π).read_known _ _ _ T _ _ _ _ _ (u.view_sound h)

theorem tag_unique {k l : ℕ} (hk : k < T) (hl : l < T)
    (he : tag T k = tag T l) : k = l := by
  have h := congrArg Fin.val he
  rw [tag_value hk,tag_value hl] at h
  omega

namespace Valid
variable (v : F.Valid A s π)
include v

theorem detects {e : Tag T} (ha : 0 < (F.paths π).μ.p a) (ht : t ≤ T)
    (h : (F.watches π ρ).slot t a = some e) :
    e = tag T t ∧ ∃ g b, ∃ Q : F.Posting π a g b t, Q.resets ρ := by
  unfold watches at h
  dsimp only at h
  split at h
  · next hh =>
    refine ⟨(Option.some.inj h).symm,?_⟩
    rcases read_cases (P M) (F.run π) π t a with ⟨r,hr⟩ | ⟨p,hp⟩
    · rw [read_at _ _ hr] at hh
      obtain ⟨hm,hu,g,b,E,d,he,hq⟩ := hh
      have w : F.Here π a t r := ⟨ha,ht,hr⟩
      refine ⟨g,b,⟨r,w,E,d,he,hm⟩,?_⟩
      rw [v.ordered.time w] at hq
      exact hq
    · unfold Macro.readAt at hh
      dsimp only at hh
      rw [show ((F.run π).node _ _ _ T t a).data = _ from hp] at hh
      exact hh.elim
  · contradiction

end Valid

namespace Posting
variable (Q : F.Posting π a g b t) (v : F.Valid A s π) (h : Q.resets ρ)
include Q v h

theorem hears : (F.watches π ρ).slot t a = some (tag T t) := by
  change (if (F.run π).readAt _ _ _ _ _ _ _ _ then _ else _) = _
  rw [read_at (t := t) _ _ Q.here.state]
  apply ite_eq_left
  refine ⟨Q.mark,Q.here.positive,g,b,Q.E,Q.d,Q.stage,?_⟩
  rw [v.ordered.time Q.here]
  exact h

theorem starts : ((F.watches π ρ).entry T (tag T t)).time a = t := by
  refine (F.watches π ρ).start_at T _ (Q.hears v h) Q.here.time ?_
  intro j hj he
  have hh := (v.detects Q.here.support (hj.le.trans Q.here.time) he).1
  exact hj.ne (tag_unique (hj.trans (Q.before v)) (Q.before v) hh.symm)

theorem dated : F.watchBirth π ρ (tag T t) a = b := by
  rw [watchBirth,Q.starts v h,read_at (t := t) _ _ Q.here.state,epochDate,Q.stage]

end Posting
end
end SFM.Prior.Control.Program
