module

public import SFM.EpochCountsWatchChanged
public import SFM.EpochCountsWatchMarks

/-!
# All repeated resets consume a new entry or a statistical trigger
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

namespace Valid
open EpochCounts (Levels Marks)
variable (v : F.Valid (W.review s π) s π) (c : F.Records (W.review s π) π ρ)
    (hn : s.n = (n:ℝ))
include v c

theorem member_iff (Q : F.Posting π a g b t) (k : D.Radius) (i : Index g.size) :
    i ∈ (Q.saved ρ).support (target π) b k ↔
      g.origin i ∈ Levels.growing ((F.table π).run (labels π) D hn) k a b t := by
  have hm := (v.rosterAt Q.here Q.stage).mem D hn (k := k) (i := i) (t := t)
  rw [(v.at_work Q.here Q.stage).2.1] at hm
  change i ∈ (((ρ g Q.d).visit t (Q.node.rows Q.here.positive) Q.E).stack
    (target π) b).support k t ↔ _
  rw [v.support c Q.here Q.stage hn k t le_rfl]
  exact hm

theorem classified {e : Tag T} (h : F.repeated π ρ e a) :
    Marks.NewMark ((F.watches π ρ).entry T) ((F.watches π ρ).exit T)
      (v.pastMarks hn ρ) e a ∨
    (∃ k, s.p (-960000) < D.radius k ∧
      Marks.NewMember ((F.watches π ρ).entry T) ((F.watches π ρ).exit T)
        (F.watchBirth π ρ) ((F.table π).run (labels π) D hn) k e a) ∨
    F.moved π ρ e a := by
  obtain ⟨g,b,t,j,P,Q,rfl,hj,hp,hq,hw,he⟩ := h
  by_cases hm : (P.saved ρ).marks (target π) b = (Q.saved ρ).marks (target π) b
  · by_cases hh : ∀ k, s.p (-960000) < D.radius k →
        (P.saved ρ).support (target π) b k = (Q.saved ρ).support (target π) b k
    · exact .inr (.inr (P.moved Q v c hp hq hw he hm hh))
    push Not at hh
    obtain ⟨k,hk,hne⟩ := hh
    have hsub : (P.saved ρ).support (target π) b k ⊆ (Q.saved ρ).support (target π) b k := by
      intro i hi
      exact (v.member_iff c hn Q k i).mpr (Levels.grows _ k a b hj.le
        ((v.member_iff c hn P k i).mp hi))
    obtain ⟨i,hi,ho⟩ := not_subset.mp (show ¬(Q.saved ρ).support (target π) b k ⊆
      (P.saved ρ).support (target π) b k from fun hr => hne (Subset.antisymm hsub hr))
    refine .inr (.inl ⟨k,hk,g.origin i,?_⟩)
    rw [P.dated v hp,P.starts v hp,he]
    exact ⟨mt (v.member_iff c hn P k i).mpr ho,(v.member_iff c hn Q k i).mp hi⟩
  · have hsub := v.marks_grow c P Q hj.le
    obtain ⟨i,hi,ho⟩ := not_subset.mp (show ¬(Q.saved ρ).marks (target π) b ⊆
      (P.saved ρ).marks (target π) b from fun hr => hm (Subset.antisymm hsub hr))
    refine .inl ⟨(b,g.origin i),?_⟩
    rw [P.starts v hp,he]
    exact ⟨mt (v.marked_iff c hn P i).mp ho,(v.marked_iff c hn Q i).mpr hi⟩

end Valid
end
end SFM.Prior.Control.Program
