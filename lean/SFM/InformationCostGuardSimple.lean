module
public import SFM.InformationCostGuardTimed
public import SFM.RelativeGainRefreshTime
public import SFM.PriorPart

/-!
# Purchasing a fixed deterministic repair list

No signal and no auxiliary form is needed. The last check always passes.
The construction also covers the empty repair list.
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

open FiniteMenu PriceTransport

private theorem simple_program (l : List (SetAt n)) {h : History (Fin n)}
    (ok : History (Fin n) → Prop) (ho : ∀ k, h ⊆ k → l ⊆ k → ok k) :
    Implements h l.length 0 (Ticket (fun k (_ : Unit) => ok k)) (fun _ g => g ()) ∅ := by
  induction l generalizing h with
  | nil =>
    intro F _ k hk
    refine ⟨fun _ => .output (),fun _ => ?_,fun _ _ _ => rfl⟩
    change ∀ t, k ⊆ t → ok t
    exact fun t ht => ho t (List.Subset.trans hk ht) (by simp)
  | cons a l ih =>
    intro F hF k hk
    have h' : ∀ t, a :: h ⊆ t → l ⊆ t → ok t := by
      intro t ht hl
      rw [List.cons_subset] at ht
      exact ho t ht.2 (List.cons_subset.mpr ⟨ht.1,hl⟩)
    obtain ⟨p,hp,hx⟩ := ih h' F hF (a :: k) (List.cons_subset_cons a hk)
    refine ⟨fun _ => .query a p,fun _ => ?_,fun x he g => ?_⟩
    · rw [Safe]
      exact hp
    · rw [Simulation.payoff]
      exact hx x he g

theorem buy_simple (l : List (SetAt n)) (hc : (l.length : ℝ) ≤ budget π u hu b E f)
    (decode : C g)
    (handle : ∀ v : Desk T G ι C, v.positive → u.paid ⊆ v.paid → l ⊆ v.paid →
      (∀ i, 0 < v.weight i → 0 < u.weight i) →
      L.holds v b E (Refresh.updated b E f hu K R.center.checked decode)) :
    ∃ w : Refresh.CachePlan ι B M (C g), R.bought w := by
  have hw := Refresh.width π b u.data.past.time (u.rows hu) E f R.center.ready.opened hc
  have hp := simple_program l (h := u.paid) (fun k => l ⊆ k) (fun _ _ h => h)
  refine R.install_timed B hp (empty_subset _) (List.Subset.refl _)
    (fun _ => decode) (fun _ _ => True) (by omega) hc ?_ ?_
  · intro i _
    simp only [miss,ite_true]
    unfold failure
    positivity
  · intro v _ hv ha hb ht _
    exact handle v hv ha (ht v.paid (List.Subset.refl _)) hb

end
end SFM.Prior.Control.Station
