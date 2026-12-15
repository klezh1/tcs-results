module

public import SFM.MeasuredSamplePlusBatch

/-!
# Selected transport visit with comparison addresses
-/

@[expose] public section
namespace SFM.Prior.Control.Station

open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open Kernels MeasuredSample PriceTransport
open CenterUpdate.Host.Epoch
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
  (B : Type) [Fintype B]
  {m : ℕ} {Λ Ω κ : Type} [Fintype Λ] [Fintype Ω] [Fintype κ] [DecidableEq κ]
  {X : CenterUpdate.Host.Epoch s n (Index m) Λ Ω} {r t₀ : X.Row}
  {Z : Finset (Index m)} {Y : X.Watch r t₀ Z} {g' : Ground m} (J : Projection Y g')
  {k : X.SlotIndex} (D : LiveProgress.Reset.Design Y.current k n (mesh s))
  (ρ : Labels (Fin n) (Fin m))
  (B₀ : PriceTransport.Model (Fin m) (Fin n) ℕ κ (Projection.Field m (mesh s)))
  (U : Finset (Fin m)) (j : ℕ) (l : List (SetAt n))
  (a : Option (B₀.Bank (mesh s)))

local notation "visit₀" => (J.priceVisit D ρ B₀ U j)
local notation "out₀" => (Model.Visit.Output (Fin n) × Form (SetAt n))


local notation "extra₀" => (allowance π u hu b E f)

theorem read_price_plus (h : Large s n) (hm : m ≤ n) (hj : j ≤ Repair.jumpCap s)
    (hc : B₀.Changes (J.model D ρ) U j)
    (hs : (visit₀).paidBefore u.paid a)
    (ha : Model.Visit.height n ≤ M.bound)
    (price : (((visit₀).charge u.paid l.toFinset a + extra₀ : ℕ) : ℝ) ≤ budget π u hu b E f)
    (hg : ∀ i, 0 < u.weight i → E.keep i → (visit₀).accurateBefore (π.sample i).val a)
    (more : Reply M.I → List (SetAt n)) (bad : ι → Prop)
    (hlen : ∀ r, ((more r).length : ℝ) ≤ 1/4 * budget π u hu b E f)
    (hbad : (∑ i, (u.rows hu).p i * (if bad i then 1 else 0)) ≤ failure n / 2)
    (save : C g)
    (handle : ∀ (v : Desk T G ι C) (z : out₀),
      v.positive → Uniform (M.observation.exactProblem IsSubmodular) π.sample v →
      l ⊆ v.paid → u.paid ⊆ v.paid → (∀ i, 0 < v.weight i → 0 < u.weight i) →
      (∀ i, 0 < v.weight i → ¬bad i ∧
        more (FiniteMenu.observe M.target (π.sample i).val (l ++ u.paid)) ⊆ v.paid) →
      (visit₀).Valid → (visit₀).Receipt l.toFinset M v.paid z →
      (∀ i, 0 < v.weight i → (E.keep i →
        (visit₀).Good (π.sample i).val ((visit₀).record z.1.1) z.1.2) ∧
          z.2.eval (π.sample i).val = z.1.2.cost (π.sample i).val) →
      L.holds v b E (Refresh.updated b E f hu K R.center.checked save)) :
    ∃ w : Refresh.CachePlan ι B M (C g), R.bought w := by
  have hsmall := J.price_small D ρ B₀ U j h hm hj
  have ht := R.padded_time (a := a) h hsmall (J.price_rounds D ρ B₀ U j) price
  have hv := J.price_valid D ρ B₀ U j h hm hc hsmall
  have he : (visit₀).error + (visit₀).exposure a ≤ failure n / 2 := by
    refine (J.price_error D ρ B₀ U j h hsmall a).trans ?_
    unfold failure
    calc
      _ = (1 / (n:ℝ)^200) / 4 := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
      _ ≤ _ := by linarith only [show 0 ≤ 1 / (n:ℝ)^200 from by positivity]
  exact R.read_batch_plus B (visit₀) l a hv
    (J.price_rate D ρ B₀ U j h hm) hs (Model.Visit.globalStock n) (n^50) (n^50)
    (J.price_mem D ρ B₀ U j h hm hc hsmall hs l.toFinset) (by omega) (by omega)
    ha (fun _ => save) E.keep more bad hlen hbad ht price he hg
    (fun v z hp hu₀ hl hs hr hm' hh hx => handle v z hp hu₀ hl hs hr hm' hv hh hx)

end
end SFM.Prior.Control.Station
