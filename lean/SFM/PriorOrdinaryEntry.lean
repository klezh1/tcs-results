module

public import SFM.PriorOrdinaryStop

/-!
# Entry and expiration

The final open-ground check and the setup visit have exactly the same
posterior. In particular a graph guard cannot acquire a new failure
in the intervening step. Expiration returns to the prior ground set.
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

variable {v : Node T ι H} {b : ℕ} {E : Epoch g ι} {d : H g}

theorem below_cap (h : Legal s π u) (ha : ¬stopped u) : posted u < s.p 63999968 :=
  lt_of_not_ge fun ht => ha (h.exhausted ht)

theorem open_legal (hv : v.data.stage = .openGround g) (hh : g.Valid v.weight (target π))
    (hc : (v.paid.length : ℝ) ≤ posted v) (hb : posted v < s.p 63999968) :
    Legal s π v := by
  refine ⟨hc,fun he => (hb.not_ge he).elim,?_,?_,?_⟩
  · simp [hv]
  · intro j hj
    rcases hj with h|h
    · cases hv.symm.trans h
      exact hh
    · cases hv.symm.trans h
  · simp [hv]

theorem setup_legal (hv : v.data.stage = .setup g) (hh : g.Valid v.weight (target π))
    (hc : (v.paid.length : ℝ) ≤ posted v) (hb : posted v < s.p 63999968) :
    Legal s π v := by
  refine ⟨hc,fun he => (hb.not_ge he).elim,?_,?_,?_⟩
  · simp [hv]
  · intro j hj
    rcases hj with h|h
    · cases hv.symm.trans h
    · cases hv.symm.trans h
      exact hh
  · simp [hv]

theorem carry
    (hl : l.length = q.plan.length) (hq : Silent u (.setup g) q)
    (hv : Unchanged u (q.finish π u l) (.setup g))
    (hu : u.positive) (ha : Task.stable s π u g) :
    Task.stable s π (q.finish π u l) g := by
  refine ⟨ha.1,?_,?_⟩
  · exact Guard.idle (D := source T ι H) (r := u) (u := q.finish π u l)
      (bits (target π)) Sum.inl s n (Program.P M) π.sample (q.main π u) l
      hl hq.length (q.past π u l) hv.weight ha.2.1
  · intro hp
    rw [hv.rows hu hp]
    exact ha.2.2 hu

variable [Fintype I]

theorem enter (hi : (D.review s π).invariant s π t u) (hu : u.positive)
    (h : u.data.stage = .openGround g) (ha : Task.stable s π u g) :
    Correct (D.review s π) s π u hu (jump (M := M) (B := B) u (.setup g)) := by
  let p := jump (M := M) (B := B) u (.setup g)
  have hs := silent (B := B) (M := M) u (.setup g)
  have hz := hi.1.2.1
  have hn : ¬stopped u := by simp [stopped,h]
  have ht := below_cap hz hn
  refine ⟨hs.admissible _ _ _ hu,?_⟩
  intro l hl
  let v := p.finish π u l
  have hv : Unchanged u v (.setup g) := hs.update hu hl
  refine ⟨setup_legal hv.stage ?_ (hv.balance hz) (hv.posted_eq.trans_lt ht),?_,?_,
    .inr ⟨fun h => h.elim hn ht.not_ge,.inr ⟨hv.posted_eq.ge,D.start h hv.stage⟩⟩,
    no_work _ u v (fun _ _ _ _ he => by cases hv.stage.symm.trans he),?_,
    hs.limit (by simp [begins,h]) hv⟩
  · rw [hv.weight]
    exact hz.retained g (.inl h)
  · change (D.review s π).extra v
    simp only [Task.review,hv.stage]
    exact carry hl.1 hs hv hu ha
  · intro _ _
    change alive s v
    simp [alive,hv.stage]
  · rw [ite_eq_right hs.local_only,add_zero]
    change dimension v ≤ dimension u
    simp [dimension,h,hv.stage]

theorem release (hi : (D.review s π).invariant s π t u) (hu : u.positive)
    (h : u.data.stage = .work g b E d) (hs : Silent u (.openGround g) q) :
    Correct (D.review s π) s π u hu q := by
  have hz := hi.1.2.1
  have hn : ¬stopped u := by simp [stopped,h]
  have ht := below_cap hz hn
  refine ⟨hs.admissible _ _ _ hu,?_⟩
  intro l hl
  let v := q.finish π u l
  have hv : Unchanged u v (.openGround g) := hs.update hu hl
  refine ⟨open_legal hv.stage ?_ (hv.balance hz) (hv.posted_eq.trans_lt ht),?_,?_,
    .inr ⟨fun h => h.elim hn ht.not_ge,.inr ⟨hv.posted_eq.ge,D.leave h hv.stage⟩⟩,
    no_work _ u v (fun _ _ _ _ he => by cases hv.stage.symm.trans he),?_,
    hs.limit (by simp [begins,h]) hv⟩
  · rw [hv.weight]
    exact (hz.work g b E d h).2.1
  · change (D.review s π).extra v
    simp [Task.review,hv.stage]
  · intro _ _
    change alive s v
    simp [alive,hv.stage]
  · rw [ite_eq_right hs.local_only,add_zero]
    change dimension v ≤ dimension u
    simp [dimension,h,hv.stage]

end
end SFM.Prior.Control
