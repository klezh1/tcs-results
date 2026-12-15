module
public import SFM.InformationCostGuardAppend
public import SFM.InformationCostGuardWeighted
public import SFM.PriorPart

/-!
# A paid observation can select a short deterministic repair

The repair list uses only the projection of the latest common sign
reply. A failed row predicate costs its ordinary posterior mass once.
The calibration failure bound remains pointwise in every other row.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open Kernels PolicyTrace MeasuredSample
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

local notation "P₀" => (M.observation.exactProblem IsSubmodular)
local notation "x₀" => (π.sample)
local notation "amount" => (Refresh.fee π b u.data.past.time (u.rows hu) E f)

private theorem project_signs {I J Q : Type} [Fintype Q] (N : Menu Q I J)
    (x : Q → ℝ) {h0 h : List Q} (hs : h0 ⊆ h) :
    N.restrictSigns h0 (N.restrictSigns h (N.signs x)) = N.restrictSigns h0 (N.signs x) := by
  funext i
  by_cases he : (N.form i).Supported h0
  · have hl := FiniteMenu.support_mono he (fun _ ha => hs ha)
    simp [Menu.restrictSigns,he,hl]
  · simp [Menu.restrictSigns,he]

variable {Z : Type} {q a : ℕ}
  (p : Policy (SetAt n) (Reply M.I) Z M.observation.Label u.paid q a)
  (save : Z → C g) (ok : ι → Z → Prop)
variable (h0 : List (SetAt n)) (more : Reply M.I → List (SetAt n))
    (bad : ι → Prop) {extra : ℕ}
local notation "seen₀" => (fun i : ι => FiniteMenu.observe M.target (Subtype.val (π.sample i)) h0)

local notation "T₀" => (withAnswer P₀ (fun _ (_ : Z) => True))

theorem adaptive_plus
    (ht : q+extra+a+1 ≤ n^50)
    (hc : ((q+extra : ℕ) : ℝ) ≤ budget π u hu b E f)
    (hlen : ∀ r, (more r).length ≤ extra)
    (hmore : ∀ i, 0 < u.weight i → ∀ w, Follows T₀ (π.sample i) p w →
      h0 ⊆ addresses u.paid w.log)
    (hbad : (∑ i, (u.rows hu).p i * (if bad i then 1 else 0)) ≤ failure n / 2)
    (hfail : ∀ i, 0 < u.weight i →
      (trial T₀ (π.sample i) p).mean (fun z => if ok i z.answer then 0 else 1) ≤ failure n / 2)
    (handle : ∀ (v : Desk T G ι C) (z : Z),
      v.positive → Uniform P₀ π.sample v → u.paid ⊆ v.paid →
      (∀ i, 0 < v.weight i → 0 < u.weight i) →
      (∀ i, 0 < v.weight i → ok i z ∧ ¬bad i ∧ more (seen₀ i) ⊆ v.paid ∧
        ∃ r, Follows T₀ (π.sample i) p r ∧ addresses u.paid r.log ⊆ v.paid ∧ r.answer = z) →
      L.holds v b E (Refresh.updated b E f hu K R.center.checked (save z))) :
    ∃ w : Refresh.CachePlan ι B M (C g), R.bought w := by
  obtain ⟨r,hr⟩ := R.work.uniform
  let queries := fun x => more (M.observation.restrictSigns h0 x)
  have hq (x) : (queries x).length ≤ extra := hlen _
  let δ (i : ι) := failure n / 2 + (if bad i then 1 else 0)
  refine R.adaptive_weighted B (Guarded.augment queries hq r p) save
    (fun i z => ok i z ∧ ¬bad i) (by omega) ?_ δ ?_ ?_ ?_
  · rw [Nat.add_comm extra q]
    exact hc
  · simp only [δ,mul_add,sum_add_distrib,← sum_mul,(u.rows hu).total,one_mul]
    linarith only [hbad]
  · intro i hi
    refine (Guarded.augment_mean T₀ (π.sample i) queries hq r p
      (fun z => @ite ℝ (ok i z ∧ ¬bad i) (Classical.propDecidable _) 0 1)).trans_le ?_
    by_cases hb : bad i
    · simp only [hb,not_true_eq_false,and_false,ite_false,Law.mean,mul_one,
        Law.total,δ,ite_true]
      exact le_add_of_nonneg_left (by unfold failure; positivity)
    · simpa only [δ,hb,ite_false,add_zero,not_false_eq_true,and_true] using hfail i hi
  intro v z hv hf hp hs hh
  refine handle v z hv hf hp hs ?_
  intro i hi
  obtain ⟨⟨ho,hb⟩,w,hw,ha,hz⟩ := hh i hi
  have he : reply T₀ (π.sample i) u.paid = r := hr i (hs i hi)
  rw [←he] at hw
  obtain ⟨w',hw',ha',hz',hq'⟩ := Guarded.augment_path T₀ (π.sample i) queries hq p hw
  have ht' := project_signs M.observation (π.sample i).val (hmore i (hs i hi) w' hw')
  refine ⟨ho,hb,?_,w',hw',by rw [ha]; exact ha',hz'.trans hz⟩
  change more (M.observation.restrictSigns h0
    (M.observation.restrictSigns (addresses u.paid w'.log)
      (M.observation.signs (π.sample i).val))) ⊆ addresses u.paid w.log at hq'
  rw [ht',←ha] at hq'
  exact hq'

end
end SFM.Prior.Control.Station
