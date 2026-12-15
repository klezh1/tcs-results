module
public import SFM.PriorOrdinaryRank

/-!
# Controller progress for a charged in-epoch experiment

An experiment can advance by spending at least one unit. On reaching
the cap it stops immediately. Otherwise the ground, active epoch and
birth date persist and only the task's local record must be updated.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι I J B : Type} [Fintype ι] [Fintype B]
    {H : Ground n → Type} {M : Kernels.Menu (SetAt n) I J}
    {s : Scale} {π : Input n ι} {u : Node T ι H} {D : Task T ι H}
    {q : Proposal T ι B H M} {l : Tape I B}
    {g : Ground n} {b : ℕ} {E : Epoch g ι} {d : H g}

theorem Proposal.prior_row (q : Proposal T ι B H M) (π : Input n ι) (u : Node T ι H)
    (l : Tape I B) (i : ι) (hi : 0 < (q.finish π u l).weight i) : 0 < u.weight i :=
  pos_of_mul_pos_left hi ((q.main π u).pilot.likelihood_nonneg _ _ _ _ _ _)

local notation "v₀" => (q.finish π u l)

/-- All facts about the controller after one paid continuation reduce to
the posting, branch and preservation of the task-specific local record. -/
theorem charged_accept (hc : Legal s π u) (hs : u.data.stage = .work g b E d)
    (ht : ¬ (countdown s (D.review s π).hn (D.review s π).rank).done u)
    (hm : ¬q.permanent) (hl : ¬q.leaving)
    (hbal : ((v₀).paid.length : ℝ) ≤ posted v₀)
    (hpay : posted u + 1 ≤ posted v₀)
    (hcost : posted v₀ ≤ posted u + q.price s u)
    (hstop : s.p 63999968 ≤ posted v₀ → (v₀).data.stage = .failed)
    (hnext : posted v₀ < s.p 63999968 → ∃ d' : H g, (v₀).data.stage = .work g b E d')
    (hrec : posted v₀ < s.p 63999968 → D.record v₀) :
    Accepted (D.review s π) s π u q l := by
  have hprog : (countdown s (D.review s π).hn (D.review s π).rank).progress u v₀ :=
    .inr ⟨ht,.inl ⟨hpay,D.limit s π _⟩⟩
  rcases lt_or_ge (posted v₀) (s.p 63999968) with hp | hp
  · obtain ⟨d',hd⟩ := hnext hp
    have hw := hc.work g b E d hs
    have hleg : Legal s π v₀ := by
      refine ⟨hbal,fun he => (hp.not_ge he).elim,?_,?_,?_⟩
      · simp [hd]
      · simp [hd]
      intro g' b' E' d'' he
      cases hd.symm.trans he
      exact ⟨hw.1.trans_le (by rw [q.time]; exact Nat.le_add_right ..),
        fun i hi => hw.2.1 i (q.prior_row π u l i hi),
        fun i hi => hw.2.2 i (q.prior_row π u l i hi)⟩
    refine ⟨hleg,?_,fun _ _ => ?_,hprog,stay_work hs hl hd (fun _ => id),?_,hcost⟩
    · simpa only [Task.review,hd] using hrec hp
    · simp [alive,hd]
    · simp [dimension,hs,hd,hm]
  · have hd := hstop hp
    have hleg : Legal s π v₀ := by
      refine ⟨hbal,?_,?_,?_,?_⟩ <;> simp [stopped,hd]
    refine ⟨hleg,?_,fun _ _ h => (hp.not_gt h).elim,hprog,
      no_work _ u v₀ (fun _ _ _ _ he => by cases hd.symm.trans he),?_,hcost⟩
    · simp [Task.review,hd]
    · simp [dimension,hd,hm]

end
end SFM.Prior.Control
