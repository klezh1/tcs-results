module

public import SFM.EpochCountsWatchHistory
public import SFM.EpochCountsWatchRead
public import SFM.EpochCountsResets

/-!
# Classifying a repeated reset at two actual endpoints

If the marking and high-support tables both agree, the failed
comparison is a displacement of either the whole joint disagreement
event or one of its orientations. Both endpoints use the retained
predicate for the same epoch.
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

def repeated (F : Program T ι B H M) (π : Input n ι) (ρ : Access D ι H)
    (e : Tag T) (a : Point ι (Reply I) B T) :=
  ∃ g b t j, ∃ P : F.Posting π a g b t, ∃ Q : F.Posting π a g b j,
    e = tag T t ∧ t < j ∧ P.resets ρ ∧ Q.resets ρ ∧
    (Q.register ρ).watch = some (P.saved ρ) ∧ ((F.watches π ρ).exit T e).time a = j

def moved (F : Program T ι B H M) (π : Input n ι) (ρ : Access D ι H)
    (e : Tag T) (a : Point ι (Reply I) B T) :=
  FilterTrigger.Ready (F.erase π) ((F.watches π ρ).entry T) (F.watchBirth π ρ)
    (labels π) s e a ∧
  FilterTrigger.Changed (F.erase π) ((F.watches π ρ).entry T) ((F.watches π ρ).exit T)
    (F.watchBirth π ρ) (labels π) s e a

namespace Posting

variable (P : F.Posting π a g b t) (Q : F.Posting π a g b j)
  (v : F.Valid A s π) (c : F.Records A π ρ)
include P Q v c

theorem moved (hp : P.resets ρ) (hq : Q.resets ρ)
    (hw : (Q.register ρ).watch = some (P.saved ρ))
    (he : ((F.watches π ρ).exit T (tag T t)).time a = j)
    (hm : (P.saved ρ).marks (target π) b = (Q.saved ρ).marks (target π) b)
    (hh : ∀ k, s.p (-960000) < D.radius k →
      (P.saved ρ).support (target π) b k = (Q.saved ρ).support (target π) b k) :
    F.moved π ρ (tag T t) a := by
  have hne := hq (P.saved ρ) hw
  let K := F.watches π ρ
  have hp' := P.at_stop (P.starts v hp)
  have hq' := Q.at_stop he
  refine ⟨P.watch_ready v c hp,hp'.triggered (source T ι H) v.ordered.stores
    (F.watchBirth π ρ) (bits (target π)) s (F.watch_known π ρ _ a) hq'
    (K.after T _) ?_⟩
  rw [P.dated v hp,P.retention v,Q.retention v]
  by_contra! h
  apply hne
  refine ⟨hm,hh,?_,?_⟩
  · intro i k
    have h₀ := h (g.origin i) (g.origin k) none
    unfold MemoryAt.gapAt
    rw [gap_eq,gap_eq]
    rw [gap_eq] at h₀
    exact h₀
  · intro i k o
    exact h (g.origin i) (g.origin k) (some o)

end Posting
end
end SFM.Prior.Control.Program
