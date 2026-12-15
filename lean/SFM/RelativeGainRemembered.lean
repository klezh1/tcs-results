module
public import SFM.PriorBoardReview
public import SFM.InformationCostRetention

/-!
# A local memory invariant for selecting live batches

To construct the controller, the retained set must be decodable before
one has proved correctness of the entire program. Only past rejections
in the current epoch matter. The dating invariant rules out an earlier
rejection with the same tag. Every continuation with nested retained
sets preserves the new invariant, independently of future choices.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset InformationCost RestrictionAudit
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}

/-- A row erased earlier in this epoch has not been reinstated. -/
def Remembered (u : Node T ι H) : Prop :=
  ∀ g b E d, u.data.stage = .work g b E d →
    ∀ j, b ≤ j → j < u.data.past.time → ∀ i, u.data.past.reject j i →
      u.data.past.owner j = tag T b ∧ ¬ E.keep i

theorem remembered_idle (u : Node T ι H)
    (h : ∀ g b E d, u.data.stage ≠ .work g b E d) : Remembered u :=
  fun g b E d hs => (h g b E d hs).elim

variable {I J B : Type} [Fintype ι] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J}
    {π : Input n ι} {u : Node T ι H}

theorem remembered_initial (π : Input n ι) :
    Remembered (State.initial π (blank T ι H)) :=
  remembered_idle _ (by intro g b E d he; cases he)

namespace Remembered

variable (hm : Remembered u)
include hm

theorem advance {leaving : Node T ι H → Prop} {q : Proposal T ι B H M} {l : Tape I B}
    (hc : Continues leaving u (q.finish π u l)) :
    Remembered (q.finish π u l) := by
  intro g b E d hs j hb hj i hr
  rw [q.past] at hr ⊢
  simp only [Memory.extend] at hr ⊢
  obtain ⟨_,h⟩ := hc g b E d hs
  by_cases hj' : j < u.data.past.time
  · rw [ite_eq_left hj'] at hr ⊢
    rcases h with ⟨_,he⟩ | ⟨E',d',he,hkeep⟩
    · omega
    obtain ⟨ho,hk⟩ := hm _ _ _ _ he j hb hj' i hr
    exact ⟨ho,fun a => hk (hkeep i a)⟩
  rw [ite_eq_right hj'] at hr ⊢
  by_cases heq : j = u.data.past.time
  · rw [ite_eq_left heq] at hr ⊢
    rcases h with ⟨he,_⟩ | ⟨E',d',he,hkeep⟩
    · simp [excluded,he] at hr
    · simp only [excluded,he] at hr
      exact ⟨by simp [tagAt,he], fun a => hr (hkeep i a)⟩
  · simp [heq] at hr

variable {g : Ground n} {b : ℕ} {E : Epoch g ι} {d : H g} {t : ℕ}
    (hd : dated t u) (hb : b < T)
    (hs : u.data.stage = .work g b E d)

include hd hb hs

omit [Fintype ι] in
theorem segment : ((source T ι H).now u).segment (tag T b) b := by
  intro j hj i hr
  change j ≤ u.data.past.time at hj
  change (if j < u.data.past.time then u.data.past.reject j else excluded u) i at hr
  change (if j < u.data.past.time then u.data.past.owner j else tagAt u) = tag T b ↔ b ≤ j
  rcases hj.eq_or_lt with he | hj
  · rw [ite_eq_right he.not_lt]
    have hu := hd.2.1
    have he' : tagAt u = tag T b := by simp [tagAt,hs]
    rw [he',tag_value hb] at hu
    rw [he',he,hd.1]
    exact iff_of_true rfl (by omega)
  rw [ite_eq_left hj] at hr ⊢
  refine ⟨fun hh => ?_, fun hjb => (hm _ _ _ _ hs j hjb hj i hr).1⟩
  have ho := hd.2.2 j (hj.trans_eq hd.1)
  rw [hh,tag_value hb] at ho
  omega

omit [Fintype ι] in
theorem retained (i : ι) :
    ((source T ι H).now u).retained b i ↔ E.keep i := by
  rw [Memory.retained_iff _ (tag T b) b (hm.segment hd hb hs)]
  constructor
  · intro h
    by_contra hn
    apply h
    refine ⟨u.data.past.time,le_rfl,?_,?_⟩
    · simp [source,Source.now,Memory.put,tagAt,hs]
    · simpa [source,Source.now,Memory.put,excluded,hs] using hn
  · rintro hk ⟨j,hj,ho,hr⟩
    have hjb := (hm.segment hd hb hs j hj i hr).mp ho
    change j ≤ u.data.past.time at hj
    rcases hj.eq_or_lt with he | hj
    · subst j
      simp [source,Source.now,Memory.put,excluded,hs,hk] at hr
    · apply (hm _ _ _ _ hs j hjb hj i _).2 hk
      change (if j < u.data.past.time then u.data.past.reject j else excluded u) i at hr
      rw [ite_eq_left hj] at hr
      exact hr

omit [Fintype ι] in
theorem registered :
    ∃ b, ∀ i, E.keep i ↔ ∀ j, b ≤ j → j ≤ ((source T ι H).now u).time →
      ¬ ((source T ι H).now u).fresh j i :=
  ⟨b, fun i => (hm.retained hd hb hs i).symm⟩

end Remembered
end
end SFM.Prior.Control

