module

public import SFM.EpochCountsPosting

/-!
# Monotone table of actual proposed marks

The table is indexed by the setup time and the ambient identity. It
grows across restarts without identifying repeated labels of different
epochs. Within a work segment a local mark can never disappear.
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
variable (v : F.Valid A s π) (c : F.Records A π ρ)
include v c

theorem earlier_marks (w : F.Here π a t u) (he : u.data.stage = .work g b E d)
    (P : F.Posting π a g b j) (hj : j < t) :
    (P.saved ρ).marks (target π) b ⊆ (ρ g d).frozen.old := by
  refine v.chain c (fun t g b R => ∀ j, ∀ P : F.Posting π a g b j, j < t →
    (P.saved ρ).marks (target π) b ⊆ R.frozen.old) ?_ ?_ w he j P hj
  · intro _ _ _ _ _ _ _ _ hb _ U h
    exact (hb.excludes U.here (U.later v) h).elim
  · intro t r w g b E d he ih k _ _ hb j U h
    have hle : j ≤ t := le_of_not_gt fun h' => hb.excludes U.here h' h
    rcases hle.eq_or_lt with h'|h'
    · subst j
      rcases U with ⟨r',w',E',d',he',hm⟩
      obtain rfl := same_time w w'
      cases he.symm.trans he'
      have hg := v.good c w he hm
      rw [Registers.after_mark _ _ _ _ _ _ hm hg]
      exact (MemoryAt.marks_eq _ _ _ hg).le
    · by_cases hm : (F r).marking
      · have hg := v.good c w he hm
        rw [Registers.after_mark _ _ _ _ _ _ hm hg]
        intro i hi
        obtain ⟨hl,hh,_⟩ := (U.saved ρ).explain _ _ (U.good v c) hi
        exact (MemoryAt.marks_eq _ _ _ hg).le
          (MemoryAt.persists _ _ _ hg (ih j U h' hi) hl hh)
      · rw [Registers.after_plain _ _ _ _ _ _ hm]
        exact ih j U h'

theorem marks_grow (P : F.Posting π a g b j) (Q : F.Posting π a g b t) (hj : j ≤ t) :
    (P.saved ρ).marks (target π) b ⊆ (Q.saved ρ).marks (target π) b := by
  rcases hj.eq_or_lt with h|h
  · subst j
    rw [P.unique Q]
  · intro i hi
    obtain ⟨hl,hh,_⟩ := (P.saved ρ).explain _ _ (P.good v c) hi
    exact MemoryAt.persists _ _ _ (Q.good v c) (v.earlier_marks c Q.here Q.stage P h hi) hl hh

end Valid

namespace Valid
variable (v : F.Valid (W.review s π) s π) (c : F.Records (W.review s π) π ρ)
    (hn : s.n = (n:ℝ))

def pastMarks (ρ : Access D ι H) (a : Point ι (Reply I) B T) (t : ℕ) :=
  ((v.counts hn D).labels a).filter fun z => ∃ j ≤ t, ∃ g, ∃ P : F.Posting π a g z.1 j,
    ∃ i ∈ (P.saved ρ).marks (target π) z.1, g.origin i = z.2

theorem marked_table (ρ : Access D ι H) (a : Point ι (Reply I) B T) :
    Monotone (v.pastMarks hn ρ a) ∧ v.pastMarks hn ρ a T ⊆ (v.counts hn D).labels a := by
  refine ⟨?_,filter_subset _ _⟩
  intro j k hjk z hz
  obtain ⟨hx,p,hp,h⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hx,p,hp.trans hjk,h⟩

include v c hn

theorem marked_iff (P : F.Posting π a g b t) (i : Index g.size) :
    (b,g.origin i) ∈ v.pastMarks hn ρ a t ↔ i ∈ (P.saved ρ).marks (target π) b := by
  constructor
  · intro h
    obtain ⟨j,hj,g',Q,l,hl,he⟩ := (mem_filter.mp h).2
    change F.Posting π a g' b j at Q
    obtain rfl := P.ground v Q
    obtain rfl := g.origin_injective he
    exact v.marks_grow c Q P hj hl
  · intro h
    exact mem_filter.mpr ⟨v.holds hn c P.here P.stage P.mark i h,t,le_rfl,g,P,i,h,rfl⟩

end Valid
end
end SFM.Prior.Control.Program
