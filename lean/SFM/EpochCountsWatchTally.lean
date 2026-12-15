module

public import SFM.EpochCountsWatchChanged
public import SFM.EpochCountsInstalled

/-!
# Paying for the first reset as well as every later one

The first posted reset in an epoch is charged to its setup. Every other
one has a unique endpoint in the public watch clock. Prices are allowed
to be zero even when the final checks would request a reset.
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

open EpochCounts (events events_card events_cover)

def firstReset (F : Program T ι B H M) (π : Input n ι) (ρ : Access D ι H)
    (i : Fin T) (a : Point ι (Reply I) B T) :=
  ∃ g b, ∃ Q : F.Posting π a g b i.val, (Q.register ρ).watch = none

def laterReset (F : Program T ι B H M) (π : Input n ι) (ρ : Access D ι H)
    (i : Fin T) (a : Point ι (Reply I) B T) :=
  ∃ e, F.repeated π ρ e a ∧ ((F.watches π ρ).exit T e).time a = i.val

theorem later_count (F : Program T ι B H M) (π : Input n ι) (ρ : Access D ι H)
    (a : Point ι (Reply I) B T) :
    events (F.laterReset π ρ) a ≤ events (F.repeated π ρ) a := by
  rw [events_card,events_card,Nat.cast_le]
  let S := univ.filter (fun i => F.laterReset π ρ i a)
  let U := univ.filter (fun e => F.repeated π ρ e a)
  have hh (i : S) := (mem_filter.mp i.property).2
  unfold laterReset at hh
  choose f hf he using hh
  have hu (i : S) : f i ∈ U := mem_filter.mpr ⟨mem_univ _,hf i⟩
  apply card_le_card_of_injective (f := fun i : S => (⟨f i,hu i⟩ : U))
  intro i j h
  have h' : f i = f j := congrArg Subtype.val h
  refine Subtype.ext (Fin.ext ?_)
  rw [← he i,← he j,h']

namespace Valid
variable (v : F.Valid A s π) (c : F.Records A π ρ)
include v c

theorem first_only {g' : Ground n} {b' : ℕ}
    (P : F.Posting π a g b j) (Q : F.Posting π a g' b' t)
    (hp : (P.register ρ).watch = none) (hq : (Q.register ρ).watch = none)
    (he : tag T b = tag T b') : j = t := by
  obtain rfl := tag_unique ((P.later v).trans (P.before v))
    ((Q.later v).trans (Q.before v)) he
  obtain rfl := P.ground v Q
  rcases lt_trichotomy j t with h|h|h
  · rcases v.carries c Q.here Q.stage with ⟨_,hn⟩|⟨_,_,_,_,hs,_⟩
    · exact (hn j h P).elim
    · cases hq.symm.trans hs
  · exact h
  · rcases v.carries c P.here P.stage with ⟨_,hn⟩|⟨_,_,_,_,hs,_⟩
    · exact (hn t h Q).elim
    · cases hp.symm.trans hs

theorem first_count (a : Point ι (Reply I) B T) :
    events (F.firstReset π ρ) a ≤ events ((F.calendar π).begun T) a := by
  rw [events_card,events_card,Nat.cast_le]
  let S := univ.filter (fun i => F.firstReset π ρ i a)
  let U := univ.filter (fun e => (F.calendar π).begun T e a)
  have hh (i : S) := (mem_filter.mp i.property).2
  unfold firstReset at hh
  choose g b Q hQ using hh
  have hu (i : S) : tag T (b i) ∈ U := mem_filter.mpr
    ⟨mem_univ _,(v.ordered.work_at (Q i).here (Q i).stage).1⟩
  apply card_le_card_of_injective (f := fun i : S => (⟨tag T (b i),hu i⟩ : U))
  intro i j h
  have h' : tag T (b i) = tag T (b j) := congrArg Subtype.val h
  exact Subtype.ext (Fin.ext (v.first_only c (Q i) (Q j) (hQ i) (hQ j) h'))

theorem charged_reset (ha : 0 < (F.paths π).μ.p a) (i : Fin T)
    (hi : 0 < F.tick π a F.meter.reset i) :
    F.tick π a F.meter.reset i ≤ 1 ∧ (F.firstReset π ρ i a ∨ F.laterReset π ρ i a) := by
  obtain ⟨g,b,Q,he⟩ := v.posting c ha (price := F.meter.reset) (fun _ => Or.inr rfl) i hi
  have h := ((v.instructions Q.here c i.isLt).at_work Q.stage Q.mark).2.2
  rw [v.ordered.time Q.here] at h
  have hq : Q.resets ρ := by
    by_contra hn
    change (F Q.node).reset ≤ if Q.resets ρ then 1 else 0 at h
    rw [ite_eq_right hn] at h
    exact hi.not_ge (he.trans_le h)
  change (F Q.node).reset ≤ if Q.resets ρ then 1 else 0 at h
  rw [ite_eq_left hq] at h
  refine ⟨he.trans_le h,?_⟩
  rcases v.carries c Q.here Q.stage with ⟨hn,_⟩|⟨t,ht,P,hp,hw,hb⟩
  · exact .inl ⟨g,b,Q,hn⟩
  · have hx := P.closes Q v ht hp hq hb
    exact .inr ⟨tag T t,⟨g,b,t,i.val,P,Q,rfl,ht,hp,hq,hw,hx⟩,hx⟩

theorem tally (ha : 0 < (F.paths π).μ.p a) :
    (F.run π).total (P M) π (blank T ι H) T F.meter.reset a ≤
      events ((F.calendar π).begun T) a + events (F.repeated π ρ) a := by
  let paid := fun i x => 0 < F.tick π x F.meter.reset i
  refine le_trans (b := events paid a) ?_
    ((events_cover _ _ _ a (fun i hi => (v.charged_reset c ha i hi).2)).trans
      (add_le_add (v.first_count c a) (F.later_count π ρ a)))
  apply sum_le_sum
  intro i _
  change F.tick π a F.meter.reset i ≤ if paid i a then 1 else 0
  split
  · next hi => exact (v.charged_reset c ha i hi).1
  · next hi => exact not_lt.mp hi

end Valid
end
end SFM.Prior.Control.Program
