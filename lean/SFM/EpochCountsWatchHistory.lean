module

public import SFM.EpochCountsWatchClock

/-!
# Chronology of the saved reset

Before any marking the watched row is empty. Once there is one, the
watch is an actual reset on the same work segment, with no intervening
reset of any kind. This includes paths with long committed batches.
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

def Quiet (F : Program T ι B H M) (π : Input n ι) (ρ : Access D ι H)
    (a : Point ι (Reply I) B T) (j k : ℕ) :=
  ∀ t, j < t → t < k → ∀ g b, ∀ Q : F.Posting π a g b t, ¬Q.resets ρ

theorem Busy.quiet (h : F.Busy π a j k) : F.Quiet π ρ a j k :=
  fun _ hj hk _ _ Q => (h.excludes Q.here hj hk).elim

theorem Quiet.extend (h : F.Quiet π ρ a j t) (hb : F.Busy π a t k)
    (h₀ : ∀ g b, ∀ Q : F.Posting π a g b t, ¬Q.resets ρ) : F.Quiet π ρ a j k := by
  intro i hj hi g b Q
  rcases lt_trichotomy i t with hlt|he|hlt
  · exact h _ hj hlt _ _ Q
  · subst i
    exact h₀ _ _ Q
  · exact (hb.excludes Q.here hlt hi).elim

def Carries (F : Program T ι B H M) (π : Input n ι) (ρ : Access D ι H)
    (a : Point ι (Reply I) B T) (g : Ground n) (b t : ℕ)
    (watch : Option (MemoryAt s D ι g)) :=
  (watch = none ∧ ∀ j, j < t → F.Posting π a g b j → False) ∨
  (∃ j, j < t ∧ ∃ Q : F.Posting π a g b j, Q.resets ρ ∧
    watch = some (Q.saved ρ) ∧ F.Quiet π ρ a j t)

namespace Valid
variable (v : F.Valid A s π) (c : F.Records A π ρ)
include v c

theorem carries (w : F.Here π a t u) (he : u.data.stage = .work g b E d) :
    F.Carries π ρ a g b t (ρ g d).watch := by
  refine v.chain c (fun t g b R => F.Carries π ρ a g b t R.watch) ?_ ?_ w he
  · intro _ _ _ _ _ _ _ _ hb
    exact .inl ⟨rfl,fun _ hj U => hb.excludes U.here (U.later v) hj⟩
  · intro j r h g b E d he ih k hj _ hb
    by_cases hm : (F r).marking
    · let Q : F.Posting π a g b j := ⟨r,h,E,d,he,hm⟩
      rw [Registers.after_mark _ _ _ _ _ _ hm (v.good c h he hm)]
      change F.Carries π ρ a g b k ((Q.saved ρ).refresh (target π) b (Q.register ρ).watch)
      unfold MemoryAt.refresh
      by_cases hr : Q.resets ρ
      · rw [ite_eq_left (show (Q.saved ρ).reset (target π) b (Q.register ρ).watch from hr)]
        exact .inr ⟨j,hj,Q,hr,rfl,hb.quiet⟩
      · rw [ite_eq_right (show ¬(Q.saved ρ).reset (target π) b (Q.register ρ).watch from hr)]
        rcases ih with ⟨hn,_⟩|⟨l,hl,U,hu,heq,hq⟩
        · change (Q.register ρ).watch = none at hn
          unfold Posting.resets at hr
          rw [hn] at hr
          exact (hr ((Q.saved ρ).reset_first _ b)).elim
        · refine .inr ⟨l,hl.trans hj,U,hu,heq,hq.extend hb ?_⟩
          intro g' b' P
          obtain ⟨rfl,rfl⟩ := Q.agreed P
          rw [Q.unique P |>.symm]
          exact hr
    · rw [Registers.after_plain _ _ _ _ _ _ hm]
      have ho (g' : Ground n) (b' : ℕ) (P : F.Posting π a g' b' j) : False := by
        have hh := P.mark
        rw [same_time P.here h] at hh
        exact hm hh
      rcases ih with ⟨hn,hno⟩|⟨l,hl,U,hu,heq,hq⟩
      · refine .inl ⟨hn,?_⟩
        intro l hl U
        rcases lt_trichotomy l j with hlt|he|hlt
        · exact hno _ hlt U
        · subst l
          exact ho _ _ U
        · exact hb.excludes U.here hlt hl
      · exact .inr ⟨l,hl.trans hj,U,hu,heq,hq.extend hb (fun _ _ P => (ho _ _ P).elim)⟩

end Valid

theorem Posting.closes (P : F.Posting π a g b t) (Q : F.Posting π a g b j)
    (v : F.Valid A s π) (ht : t < j) (hp : P.resets ρ) (hq : Q.resets ρ)
    (h : F.Quiet π ρ a t j) : ((F.watches π ρ).exit T (tag T t)).time a = j := by
  let K := F.watches π ρ
  apply le_antisymm
  · apply K.exit_le
    exact ⟨(P.starts v hp).trans_le ht.le,.inr (.inl ⟨tag T j,Q.hears v hq,
      fun e => ht.ne (tag_unique (P.before v) (Q.before v) e.symm)⟩)⟩
  · apply K.before_exit _ _ Q.here.time
    intro l hl hj
    refine ⟨not_false,?_⟩
    intro f hf
    obtain ⟨rfl,g',b',R,hr⟩ := v.detects Q.here.support (hj.le.trans Q.here.time) hf
    rcases ((P.starts v hp).symm.trans_le hl).eq_or_lt with e|e
    · exact congrArg (tag T) e.symm
    · exact (h _ e hj _ _ R hr).elim

end
end SFM.Prior.Control.Program
