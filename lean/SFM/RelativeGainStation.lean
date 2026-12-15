module
public import SFM.RelativeGainReadFull
public import SFM.RelativeGainComplete

/-!
# A supported cache reading at an actual station

The successful pilot exposes a single public draw, one address list
and a single final reply. Certificates need only hold for those rows
that remain possible under this same word. No per-row choices of a
different cache or a different measured output are permitted.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)
  {k : ℕ} {X : Type*}

theorem reading (D : Refresh.Reading ι M (C g) k X) (hsafe : D.safe π u)
    (hq : (D.q:ℝ) ≤ Refresh.fee π b u.data.past.time (u.rows hu) E f + Refresh.reserved f)
    (handle : ∀ (v : Desk T G ι C) (c : C g) i a,
      v.positive → u.paid ⊆ v.paid → (∀ j, 0 < v.weight j → 0 < u.weight j) →
      D.Output (π := π) (u := u) v c i a →
        L.holds v b E (Refresh.updated b E f hu K R.center.checked c)) :
    ∃ p : Refresh.CachePlan ι (Fin k) M (C g), R.bought p := by
  obtain ⟨r,hr⟩ := R.work.uniform
  have hstart : ∀ j, 0 < u.weight j →
      r = FiniteMenu.observe M.target (π.sample j).val u.paid := fun j hj => (hr j hj).symm
  refine ⟨D.full r,D.full_offer r b E f hu R.work.ready.opened hstart hsafe hq,?_⟩
  intro l c hs
  obtain ⟨i,a,hout⟩ := D.full_output r b E f hu K R.center.checked hstart l c hs
  exact handle _ c i a hs.positive hs.paid hs.previous hout

theorem buy_reading (D : Refresh.Reading ι M (C g) k X) (hsafe : D.safe π u)
    (hq : (D.q:ℝ) ≤ Refresh.fee π b u.data.past.time (u.rows hu) E f + Refresh.reserved f)
    (handle : ∀ (v : Desk T G ι C) (i : Fin k) (a : Reply M.I),
      0 < D.draw.law.p i → v.positive → v.paid = D.paid u.paid i →
      (∀ j, 0 < v.weight j →
        0 < u.weight j ∧ a = FiniteMenu.observe M.target (π.sample j).val v.paid ∧ D.check i a j) →
        L.holds v b E (Refresh.updated b E f hu K R.center.checked (D.close i a))) :
    ∃ p : Refresh.CachePlan ι (Fin k) M (C g), R.bought p := by
  apply R.reading D hsafe hq
  intro v c i a hv _ hprev hout
  rw [hout.cache]
  exact handle v i a hout.positive hv hout.addresses
    (fun j hj => ⟨hprev j hj,hout.rows j hj⟩)

end
end SFM.Prior.Control.Station
