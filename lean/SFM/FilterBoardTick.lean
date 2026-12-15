module

public import SFM.FilterBoardLocal

/-!
# Certifying a combined cleanup proposal on the board

Both administrative updates and terminating graph sweeps are supported.
A sweep with no new deletion may immediately launch a longer proposal.
Only a continuing cleanup step needs to cost exactly one tick.
-/

@[expose] public section
namespace SFM.Prior.Control.FilterAccess
open Finset Budget RestrictionAudit InformationCost Movement Resample
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}
    {I J B : Type} [Fintype ι] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J}
    {D : FilterAccess ι H} {s : Scale} {π : Input n ι}
    {forecast : Node T ι H → ι → Prop}
    {u v : Node T ι H} {hu : u.positive} {q : Proposal T ι B H M}
    {g : Ground n} {b : ℕ} {E : Epoch g ι} {d d' : H g}
    (K : FilterSweep.Control.Tick (target π) s (D.prior d) (u.rows hu) E (D.store d))

structure Reports : Prop where
  sweep : q.sweeping ↔ K.sweep
  move : q.merging = K.move
  quiet : ¬q.first

variable {K}

namespace Reports
variable (h : Reports (q := q) K) (hs : u.data.stage = .work g b E d)
include h hs

theorem launch : D.Launch s π u hu q := by
  refine ⟨fun _ => ⟨_,_,_,_,hs⟩, fun _ _ _ _ _ hf => (h.quiet hf).elim, ?_, ?_⟩
  · intro _ _ _ _ _ _
    rw [h.move,h.sweep]
    exact em _
  · intro _ _ _ _ he e hm
    cases hs.symm.trans he
    rw [h.move] at hm
    exact ⟨(K.moved hm).2.1,(K.moved hm).2.2.1.le⟩

theorem after (hv : v.data.stage = .work g b K.epoch d')
    (hμ : D.prior d' = D.prior d) (hstore : D.store d' = K.store)
    (hp : D.pending d' → D.pending d) (hd : K.move ≠ none → D.due d')
    (hl : K.continues → q.plan.length = 1) :
    D.After s π forecast u hu q v := by
  refine ⟨?_,?_,?_,?_⟩
  · intro _ _ _ he
    cases hs.symm.trans he
  · intro _ _ _ _ he e hm
    cases hs.symm.trans he
    rw [h.move] at hm
    obtain ⟨hc,_,_,ha⟩ := K.moved hm
    exact ⟨hl hc,_,_,hv,hd (by rw [hm]; simp),fun i hi => ((ha i).mp hi).2⟩
  · intro _ _ _ _ _ _ he he'
    cases hs.symm.trans he
    cases hv.symm.trans he'
    rw [h.move]
    refine ⟨hμ,hstore.trans ?_,K.emits,fun ha => ⟨hp ha,h.quiet⟩⟩
    rw [K.store_eq,FilterAccess.next,h.sweep]
  · intro _ _ _ _ _ _ he he'
    cases hs.symm.trans he
    cases hv.symm.trans he'
    intro i hi hn
    have hc : K.continues := by
      by_contra he
      rw [(K.exited he).2.1] at hn
      exact hn hi
    rw [h.move,hstore,h.sweep]
    exact .inr ⟨hl hc,K.loss i hi hn⟩

theorem advance (hμ : D.prior d' = D.prior d) (hstore : D.store d' = K.store)
    (hp : D.pending d' → D.pending d) (hd : K.move ≠ none → D.due d')
    (hq : Silent u (.work g b K.epoch d') q) :
    D.Local s π forecast u hu q :=
  ⟨h.launch hs, fun _ hw => h.after hs (hq.update hu hw).stage hμ hstore hp hd
    (fun _ => hq.length)⟩

theorem done (hc : ¬K.continues)
    (hnext : ∀ w, q.supports π u w → Idle (q.finish π u w) ∨
      ∃ d', (q.finish π u w).data.stage = .work g b E d' ∧
        D.prior d' = D.prior d ∧ D.store d' = K.store ∧ (D.pending d' → D.pending d)) :
    D.Local s π forecast u hu q := by
  have hn : K.move = none := (K.exited hc).1
  refine ⟨h.launch hs, fun w hw => ?_⟩
  rcases hnext w hw with hi|⟨d',he,hμ,hstore,hp⟩
  · exact hi.after (h.move.trans hn)
  have he' : (q.finish π u w).data.stage = .work g b K.epoch d' := by
    rw [(K.exited hc).2.1,he]
  exact h.after hs he' hμ hstore hp (fun hh => (hh hn).elim) (fun hh => (hc hh).elim)

end Reports

end
end SFM.Prior.Control.FilterAccess
