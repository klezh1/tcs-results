module

public import SFM.PriorOrdinaryEntry

/-!
# Bookkeeping within an epoch

The retained rows and the conditional labels may change even when the
ordinary posterior does not. Every such step is justified by a decrease
of the internal work rank. The price of these steps is zero.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}

variable {I J B : Type} [Fintype ι] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J}

variable {s : Scale} {π : Input n ι} {u : Node T ι H} {A : Review T ι H}
    {q : Proposal T ι B H M}

variable {D : Task T ι H} {g : Ground n} {t : ℕ} {l : Tape I B}

variable {b : ℕ} {E E' : Epoch g ι} {d d' : H g} {v : Node T ι H}

theorem work_legal (hv : v.data.stage = .work g b E d)
    (hu : b < v.data.past.time)
    (hh : g.Valid v.weight (target π)) (he : E.Valid (target π) v.weight)
    (hc : (v.paid.length : ℝ) ≤ posted v) (hb : posted v < s.p 63999968) :
    Legal s π v := by
  refine ⟨hc,fun h => (hb.not_ge h).elim,?_,?_,?_⟩
  · simp [hv]
  · simp [hv]
  · intro k a B z hz
    cases hv.symm.trans hz
    exact ⟨hu,hh,he⟩

variable [Fintype I]

theorem store_work (hi : (D.review s π).invariant s π t u) (hu : u.positive)
    (h : u.data.stage = .work g b E d) (hs : Silent u (.work g b E' d') q)
    (hn : ¬q.leaving) (he : E'.Valid (target π) u.weight)
    (hk : ∀ i, E'.keep i → E.keep i)
    (hc : D.key u ≤ n^20)
    (update : ∀ l, q.supports π u l → Unchanged u (q.finish π u l) (.work g b E' d') →
      D.record (q.finish π u l) ∧ D.key (q.finish π u l) < D.key u) :
    Correct (D.review s π) s π u hu q := by
  have hz := hi.1.2.1
  have ho : ¬stopped u := by simp [stopped,h]
  have hb : ¬begins u := by simp [begins,h]
  have ht := below_cap hz ho
  obtain ⟨ht',hg,_⟩ := hz.work g b E d h
  refine ⟨hs.admissible _ _ _ hu,?_⟩
  intro l hl
  let v := q.finish π u l
  have hv : Unchanged u v (.work g b E' d') := hs.update hu hl
  obtain ⟨hf,hd⟩ := update l hl hv
  refine ⟨work_legal hv.stage ?_ ?_ ?_ (hv.balance hz) (hv.posted_eq.trans_lt ht),?_,?_,
    .inr ⟨fun h => h.elim ho ht.not_ge,.inr ⟨hv.posted_eq.ge,D.advance h hv.stage hd hc⟩⟩,
    stay_work h hn hv.stage hk,?_,hs.limit hb hv⟩
  · exact (q.time π u l).symm ▸ (ht'.trans_le (Nat.le_add_right _ _))
  · rwa [hv.weight]
  · rwa [hv.weight]
  · change (D.review s π).extra v
    simp only [Task.review,hv.stage]
    exact hf
  · intro _ _
    change alive s v
    simp [alive,hv.stage]
  · rw [ite_eq_right hs.local_only,add_zero]
    change dimension v ≤ dimension u
    simp [dimension,h,hv.stage]

end
end SFM.Prior.Control
