module

public import SFM.EpochCountsTrace
public import SFM.EpochCountsCalibration
public import SFM.InformationCostKept

/-!
# The actual support and marking schedule of a finite-prior controller

At setup the eligible labels are the current permanent representatives.
Each work boundary is an ordinary matching check. A marking boundary
is a work boundary where the proposal reports the end of a sweep. The
public clocks already account for committed batches and early exits.
-/

@[expose] public section
namespace SFM.Prior.Control.Program
open Finset Budget Movement Resample RestrictionAudit InformationCost Information
open EpochCounts (Grid Schedule Marking.Program)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
  {H : Ground n → Type} {s : Scale} {M : Kernels.Menu (SetAt n) I J}
  (F : Program T ι B H M) (π : Input n ι)

abbrev labels (π : Input n ι) :=
  RelativeGain.bits (Prod.fst : Point ι (Reply I) B T → ι) (bits (target π))

abbrev table :=
  (F.run π).schedule (P M) π (blank T ι H) T ((source T ι H).ticket enabled)
    (close (fun u => (F u).leaving)) roster check

abbrev erase :=
  ((source T ι H).log (P M) (F.run π) π (blank T ι H)).erase (T := T)

def marking (j : ℕ) (a : Point ι (Reply I) B T) :=
  (F.run π).readAt (P M) π (blank T ι H) T False (fun u => (F u).marking) j a

def book : EpochCounts.Marking.Program (F.table π) where
  awake e j a := (F.table π).available j a e ∧ F.marking π j a
  known e j a a' h := by
    apply and_congr
    · exact ⟨fun h' => ((F.table π).current_birth h h').1,
        fun h' => ((F.table π).current_birth h.symm h').1⟩
    · exact iff_of_eq ((F.run π).read_known _ _ _ T _ _ j _ _ h)
  when_on _ _ _ h := ⟨h.1.1.le,h.1.2.1⟩
  erase := F.erase π

theorem free (e : Tag T) (a : Point ι (Reply I) B T) (b : Bool) :
    Sum.inl b ∉ (F.table π).active e a := by
  change Sum.inl b ∉ (F.run π).readAt (P M) π (blank T ι H) T ∅ roster
    (((F.calendar π).entry T e).time a) a
  unfold Macro.readAt
  dsimp only
  split
  · exact roster_excludes _ _
  · exact notMem_empty _

variable {F π} {A : Review T ι H} {a : Point ι (Reply I) B T} {t : ℕ} {u : Node T ι H}
  {e : Tag T} {g : Ground n} {b : ℕ} {E : Epoch g ι} {d : H g}

namespace Valid
variable (v : F.Valid A s π)
include v

theorem distinct (ha : 0 < (F.paths π).μ.p a) :
    EpochCounts.Marks.Distinct (F.table π).born ((F.calendar π).begun T) a := by
  intro e f he hf h
  obtain ⟨_,_,_,_,h₁⟩ := v.ordered.begun e ha he
  obtain ⟨_,_,_,_,h₂⟩ := v.ordered.begun f ha hf
  exact h₁.trans ((congrArg (tag T) h).trans h₂.symm)

theorem at_work (w : F.Here π a t u) (he : u.data.stage = .work g b E d) :
    (F.table π).available t a (tag T b) ∧ ((F.table π).born (tag T b)).time a = b ∧
      (F.table π).active (tag T b) a = EpochCounts.Ground.active g := by
  obtain ⟨_,hb,ht,_⟩ := v.ordered.work_at w he
  obtain ⟨hlt,⟨r,hr,hs⟩,_⟩ := v.ordered.path w he
  refine ⟨⟨hb.trans_lt hlt,ht,?_⟩,hb,?_⟩
  · exact (read_at False check w.state).trans (by simp [check,he]) |>.mpr trivial
  · change (F.run π).readAt (P M) π (blank T ι H) T ∅ roster
      (((F.calendar π).entry T (tag T b)).time a) a = _
    rw [hb,read_at _ _ hr,roster,hs]

theorem awake (ha : 0 < (F.paths π).μ.p a) (hp : (F.book π).awake e t a) :
    ∃ u, F.Here π a t u ∧ ∃ g b E d, u.data.stage = .work g b E d ∧
      e = tag T b ∧ (F u).marking := by
  have ht : t ≤ T := hp.1.2.1.trans ((F.table π).intervals.last _ _)
  have h : (F.run π).readAt (P M) π (blank T ι H) T False check t a := hp.1.2.2
  rcases read_cases (P M) (F.run π) π t a with ⟨r,hr⟩|⟨q,hq⟩
  · rw [read_at _ _ hr] at h
    have hw : F.Here π a t r := ⟨ha,ht,hr⟩
    have hm : (F r).marking := (read_at False (fun u => (F u).marking) hr).mp hp.2
    unfold check at h
    cases he : r.data.stage with
    | work g b E d =>
      exact ⟨r,hw,g,b,E,d,he,(F.table π).unique hp.1 (v.at_work hw he).1,hm⟩
    | _ => simp [he] at h
  · unfold read at hq
    simp [Macro.readAt,hq] at h

end Valid
end
end SFM.Prior.Control.Program
