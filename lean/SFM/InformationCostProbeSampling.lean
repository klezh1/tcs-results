module

public import SFM.InformationCostProbeRoute
public import SFM.RelativeGainEarlyRoute

/-!
# A complete local decision for the sampling phase

Information tests can repeat before any exclusions are made. For a
quiet prior, the slab estimate and loss forecast are used on that
very same prior. Only the application-dependent record invariant
remains to check at the outputs of the two branches.
-/

@[expose] public section
namespace SFM.Prior.Control.Probe
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T t : ℕ} {ι : Type} [Fintype ι] {s : Scale}
    {G : Grid s n} {C : Ground n → Type} {g : Ground n}
    {B : Type} [Fintype B] {M : FiniteMenu.Global n}
    {π : Input n ι} {u : Desk T G ι C} {b : ℕ} {E : Epoch g ι}
    {f : File s G ι C g} {D : Task T ι (File s G ι C)}

    {V : CenterUpdate.Host.Epoch s n (Index g.size) (Index n) ι}
    {U : V.Standard} {S : SetAt n} {hu : u.positive}

theorem route (M : FiniteMenu.Global n) (B : Type) [Fintype B]
    (hi : (D.review s π).invariant s π t u) (hu : u.positive)
    (hk : D.key = priority π) (h : u.data.stage = .work g b E f) (hp : f.pending)
    (U : V.Standard) (R : SlabLocal.Stored n V.initial.Survivor)
    (hgood : ∀ i, 0 < u.weight i → R.Good g.labels U.birth.layout s (U.size g) (table π i))
    (S : SetAt n) (hS : S ∈ u.paid)
    (hbest : ∀ i, 0 < u.weight i → table π i S ≤ table π i R.witness)
    (hs : g.Separated (distance (u.rows hu) (target π)) (s.p (-32000032)))
    (hc : Current π hu V)
    (testing : ∀ e : TrialAt M π.sample B s u, (testsAt M π.sample B s u hu).profitable s e →
      let q := testAgain e b E (fun _ _ => f.ordinary π b u.data.past.time (u.rows hu)) False False
      ∀ l, q.supports π u l → posted (q.finish π u l) < s.p 63999968 → D.record (q.finish π u l))
    (record : Nonempty (Check M π hu U S) →
      let q := first M.observation B π hu b E f (loss π U S)
      ∀ l, q.supports π u l → Unchanged u (q.finish π u l) (stage π hu b E f (loss π U S)) →
      D.record (q.finish π u l)) :
    HasRoute B M.observation D π M.target u hu := by
  have hw := hi.1.2.1
  have hg := (hw.work _ _ _ _ h).2.1
  rcases decision M π B hu U R hgood S hS hbest hg hs hc with ⟨e,he⟩ | hq
  · exact ⟨_,testAgain.route e b E f hu hw h
      (fun ht => Legal.no_tag s π u hw ht (by simp [enabled,h])) he hp (testing e he)⟩
  · exact ⟨_,first_route hi hk h hp hq (record hq)⟩

end
end SFM.Prior.Control.Probe
