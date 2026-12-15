module

public import SFM.MeasuredSamplePlusBudget
public import SFM.InformationCostGuardStockPlus

/-!
# A comparison list after the transport batch

The front is a subset of every paid path, so the restricted reply
is available before the final list is chosen. The row mask and
the conditional transport failure each consume half the allowance.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open Kernels MeasuredSample PriceTransport PriceTransport.Model
open MeasuredSample.Mesh.Bin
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
  {α γ ρ κ Z : Type} [Fintype α] [Fintype ρ] [Fintype κ] [Fintype Z]
  [DecidableEq α] [DecidableEq ρ] [DecidableEq κ] [LinearOrder γ]
  {A : Model α (Fin n) γ ρ Z} {D : Model α (Fin n) γ κ Z}
  (V : Visit D A) (l : List (SetAt n)) (a : Option (D.Bank V.N))

local notation "out₀" => (Visit.Output (Fin n) × Form (SetAt n))
local notation "amount" => (Refresh.fee π b u.data.past.time (u.rows hu) E f)

local notation "extra₀" => (allowance π u hu b E f)

theorem read_batch_plus
    (hv : V.Valid) (rate : Rate κ V.m V.L V.J V.C) (hs : V.paidBefore u.paid a)
    (S : Finset (Setup.Offer (Fin n) (Visit.Output (Fin n)))) (Q H : ℕ)
    (hc : V.batch u.paid l.toFinset a ∈ S)
    (hq : V.charge u.paid l.toFinset a ≤ Q) (hb : V.lengthBits a ≤ H)
    (ha : Setup.Offer.height S Q H n ≤ M.bound)
    (save : out₀ → C g) (relevant : ι → Prop)
    (more : Reply M.I → List (SetAt n)) (bad : ι → Prop)
    (hlen : ∀ r, ((more r).length : ℝ) ≤ 1/4 * budget π u hu b E f)
    (hbad : (∑ i, (u.rows hu).p i * (if bad i then 1 else 0)) ≤ failure n / 2)
    (ht : V.charge u.paid l.toFinset a + extra₀ + V.lengthBits a + 1 ≤ n^50)
    (price : ((V.charge u.paid l.toFinset a + extra₀ : ℕ) : ℝ) ≤ amount + Refresh.reserved f)
    (hd : V.error + V.exposure a ≤ failure n / 2)
    (hg : ∀ i, 0 < u.weight i → relevant i → V.accurateBefore (π.sample i).val a)
    (handle : ∀ (v : Desk T G ι C) (z : out₀),
      v.positive → Uniform (M.observation.exactProblem IsSubmodular) π.sample v →
      l ⊆ v.paid → u.paid ⊆ v.paid → (∀ i, 0 < v.weight i → 0 < u.weight i) →
      (∀ i, 0 < v.weight i → ¬bad i ∧
        more (FiniteMenu.observe M.target (π.sample i).val (l ++ u.paid)) ⊆ v.paid) →
      V.Receipt l.toFinset M v.paid z →
      (∀ i, 0 < v.weight i → (relevant i → V.Good (π.sample i).val (V.record z.1.1) z.1.2) ∧
        z.2.eval (π.sample i).val = z.1.2.cost (π.sample i).val) →
      L.holds v b E (Refresh.updated b E f hu K R.center.checked (save z))) :
    ∃ w : Refresh.CachePlan ι B M (C g), R.bought w := by
  obtain ⟨r,hr⟩ := R.reply_ordinary
  obtain ⟨reader⟩ := hv.batch_reader rate hs S Q H hc hq hb ha (x := π.sample)
    (ν := ordinary u hu) (M := M) r hr
  have hm (i : ι) := (mem_ordinary u hu i).mpr
  refine R.read_ticket_stock_plus B reader save (V.guard π.sample relevant) (l ++ u.paid)
    more bad ht price (more_length hlen) ?_ hbad hm ?_ ?_
  · intro k z hk hz
    have paid := (Visit.receipt (V := V) (M := M) hz).1.paid
    intro x hx
    rcases List.mem_append.mp hx with hl | hu'
    · exact List.mem_toFinset.mp (paid (List.mem_toFinset.mpr hl))
    · exact hk hu'
  · intro i hi
    exact hv.batch_failure rate hs reader (hm i hi) (by unfold failure; positivity)
      hd (hg i hi)
  intro v z hv' hu₀ hp hu' hz hu''
  obtain ⟨paid,he⟩ := Visit.receipt (V := V) (M := M) hz
  have hl : l ⊆ v.paid := fun _ h => List.mem_toFinset.mp (paid.paid (List.mem_toFinset.mpr h))
  exact handle v z hv' hu₀ hl hp hu' (fun i hi => ⟨(hu'' i hi).1,(hu'' i hi).2.1⟩) paid
    (fun i hi =>
    Visit.receipt_ok (V := V) (x := π.sample) (relevant := relevant) (i := i)
      (z := z) he (hu'' i hi).2.2)

end
end SFM.Prior.Control.Station
