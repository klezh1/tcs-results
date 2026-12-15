module

public import SFM.PriorPassive

/-!
# Absorption, stopping, and opening an epoch

On a terminal board there are no further queries and the ordinary row
law stays fixed. A ready open ground set with no free labels yields the
expanded minimum, even if no epoch has ever been started.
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

variable {a : Stage ι H} {v : Node T ι H}

theorem Unchanged.balance (h : Unchanged u v a) (hj : Legal s π u) :
    (v.paid.length : ℝ) ≤ posted v := by
  rw [h.paid,h.posted_eq]
  exact hj.balance

theorem Unchanged.move_solution (h : Unchanged u v a) {x : SetAt n} (hsol : Control.solution s π u x) :
    Control.solution s π v x := by
  intro hv
  have hu : u.positive := by simpa only [State.positive,State.mass,h.weight] using hv
  obtain ⟨G,hh,hg⟩ := hsol hu
  exact ⟨G,by rwa [h.rows hu hv],fun i hi => hg i (by rwa [← h.weight])⟩

theorem Silent.limit (h : Silent u a q) (hb : ¬begins u)
    (hj : Unchanged u (q.finish π u l) a) :
    posted (q.finish π u l) ≤ posted u + q.price s u := by
  rw [hj.posted_eq,h.price s hb,add_zero]

variable [Fintype I]

theorem absorb (hi : (D.review s π).invariant s π t u) (hu : u.positive)
    (ht : stopped u) :
    Correct (D.review s π) s π u hu (jump (M := M) (B := B) u u.data.stage) := by
  have hs := silent (B := B) (M := M) u u.data.stage
  have hz := hi.1.2.1
  refine ⟨hs.admissible _ s π hu,?_⟩
  intro l hl
  let v := (jump (M := M) (B := B) u u.data.stage).finish π u l
  have hv : Unchanged u v u.data.stage := hs.update hu hl
  have hstop : stopped v := by unfold stopped; rw [hv.stage]; exact ht
  have hn : ¬begins u := by
    unfold stopped at ht
    unfold begins
    cases he : u.data.stage <;> simp_all
  have he : Legal s π v := by
    refine ⟨hv.balance hz,fun _ => hstop,?_,?_,?_⟩
    · intro a ha
      exact hv.move_solution (hz.terminal _ (hv.stage.symm.trans ha))
    · intro g h
      rw [hv.stage] at h
      rw [hv.weight]
      exact hz.retained _ h
    · intro g b E d h
      unfold stopped at hstop
      simp [h] at hstop
  refine ⟨he,?_,?_,.inl (.inl hstop),?_,?_,hs.limit hn hv⟩
  · change (D.review s π).extra v
    change (match v.data.stage with
      | .setup g => Task.stable s π v g
      | .work .. => D.record v
      | _ => True)
    unfold stopped at hstop
    cases h : v.data.stage <;> simp_all
  · intro hw _ hp
    change v.data.stage ≠ _
    rw [hv.stage]
    exact hw (hv.posted_eq ▸ hp)
  · exact no_work _ u v fun _ _ _ _ h => by
      unfold stopped at hstop
      simp [h] at hstop
  · rw [ite_eq_right hs.local_only,add_zero]
    change dimension v ≤ dimension u
    simp [dimension,hv.stage]

theorem Silent.return_set {x : SetAt n} (hs : Silent u (.answer x) q) (hi : (D.review s π).invariant s π t u) (hu : u.positive)
    (hb : ¬begins u) (hx : Control.solution s π u x) :
    Correct (D.review s π) s π u hu q := by
  refine ⟨hs.admissible _ s π hu,?_⟩
  intro l hl
  let v := q.finish π u l
  have hv : Unchanged u v (.answer x) := hs.update hu hl
  have ht : stopped v := by simp [stopped,hv.stage]
  have he : Legal s π v := by
    refine ⟨hv.balance hi.1.2.1,fun _ => ht,?_,?_,?_⟩
    · intro a ha
      cases hv.stage.symm.trans ha
      exact hv.move_solution hx
    · simp [hv.stage]
    · simp [hv.stage]
  refine ⟨he,?_,?_,.inl (.inl ht),?_,?_,hs.limit hb hv⟩
  · change (D.review s π).extra v
    simp [Task.review,hv.stage]
  · intro _ _
    change alive s v
    simp [alive,hv.stage]
  · exact no_work _ u v fun _ _ _ _ h => by cases hv.stage.symm.trans h
  · rw [ite_eq_right hs.local_only,add_zero]
    change dimension v ≤ dimension u
    simp [dimension,hv.stage]

theorem return_set (hi : (D.review s π).invariant s π t u) (hu : u.positive)
    (hb : ¬begins u) {x : SetAt n} (hx : Control.solution s π u x) :
    Correct (D.review s π) s π u hu (jump (M := M) (B := B) u (.answer x)) :=
  (silent u (.answer x)).return_set hi hu hb hx

theorem fixed (hi : (D.review s π).invariant s π t u) (hu : u.positive)
    (h : u.data.stage = .openGround g) (hg : g.size = 0) :
    Correct (D.review s π) s π u hu
      (jump (M := M) (B := B) u (.answer (expand g.labels ∅))) := by
  refine return_set hi hu (by simp [begins,h]) (exact_solution s π u _ ?_)
  exact Ground.Valid.solved (f := fun i => (π.sample i).val)
    (hi.1.2.1.retained g (.inl h)) hg

end
end SFM.Prior.Control
