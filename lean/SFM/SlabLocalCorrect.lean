module

public import SFM.SlabLocalProposal

/-!
# Correctness of setup with an application-specific epoch record

The callback at successful setup receives the retained address witness,
paid width coefficients, ordinary history and common signs. Its sole
obligation is the application's own work-state predicate. All generic
controller, termination and risk clauses are discharged here.
-/

@[expose] public section
namespace SFM.Prior.Control.Installation
open Finset Budget RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T t : ℕ} {Ω B : Type} [Fintype Ω] {H : Ground n → Type}
    {s : Scale} {π : Input n Ω} {u : Node T Ω H} {D : Task T Ω H}
    {g : Ground n} (J : Installation D s π t u g) (G : Grid s n) (hu : u.positive)
    (M : FiniteMenu.Global n) [Fintype B] (data : J.Callback G hu M B)

local notation "q₀" => (J.proposal G hu M data)

structure Receipt (l : Tape M.I B) (v : Node T Ω H)
    (R : J.Data G hu) (r : Reply M.I) : Prop where
  positive : v.positive
  length : l.length = (q₀).plan.length
  time : v.data.past.time = t + l.length
  stage : v.data.stage = .work g t (Epoch.start g Ω) (data l v.paid v.weight R r)
  post : posted v = posted u + fee s
  below : posted v < s.p 63999968
  credit : (v.paid.length : ℝ) + 1/2 * s.p 1 * s.p 31999936 ≤ posted v
  paid : R.Known M g.labels (J.layout G hu) v.paid
  previous : ∀ i, 0 < v.weight i → 0 < u.weight i
  reply : ∀ i, 0 < v.weight i → r = FiniteMenu.observe M.target (π.sample i).val v.paid
  certified : ∀ i, 0 < v.weight i →
    R.Good g.labels (J.layout G hu) s (J.sizes G hu) (π.sample i).val

theorem correct
    (handle : ∀ l R r, J.Receipt G hu M data l ((q₀).finish π u l) R r →
      D.record ((q₀).finish π u l)) :
    Correct (D.review s π) s π u hu q₀ := by
  refine ⟨J.admissible G hu M data,fun l hs => ?_⟩
  obtain ⟨R,r,b,w⟩ := J.update G hu M data l hs
  have hprev := fun i hi => (w.rows i hi).1
  apply J.accept hs w.post w.cost (J.price G hu M data).ge hprev (fun h => h) (fun h => h)
  by_cases ok : b = true ∧ posted u + fee s < s.p 63999968
  · have hb := w.branch.trans (ite_eq_left ok)
    have hl := w.post.trans_lt ok.2
    refine .inr ⟨_,hb,hl,handle l R r ?_⟩
    exact ⟨hs.2,hs.1, ((q₀).time π u l).trans (by rw [J.now]),hb,w.post,hl,
      J.reserve w.post w.cost,w.paid,hprev,fun i hi => (w.rows i hi).2.1,
      fun i hi => (w.rows i hi).2.2 ok.1⟩
  · exact .inl ⟨w.branch.trans (ite_eq_right ok),fun hp =>
      (le_of_not_gt (fun h => ok ⟨w.passed.mp hp,h⟩)).trans_eq w.post.symm⟩

end
end SFM.Prior.Control.Installation
