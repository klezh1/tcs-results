module

public import SFM.InformationCostGuardStock
public import SFM.RestrictionAuditSetupVisit

/-!
# Paying for one visit with the refresh transaction

The guard probability is bounded on the full ordinary posterior,
including erased rows. Payment and equality of the affine charge hold
on all surviving rows. Transport accuracy is needed only on relevant
rows with an accurate incoming bank.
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
  (V : Visit D A) (W : Finset (SetAt n)) (a : Option (D.Bank V.N))

local notation "out₀" => (Visit.Output (Fin n) × Form (SetAt n))
local notation "amount" => (Refresh.fee π b u.data.past.time (u.rows hu) E f)

theorem read_batch
    (hv : V.Valid) (rate : Rate κ V.m V.L V.J V.C) (hs : V.paidBefore u.paid a)
    (S : Finset (Setup.Offer (Fin n) (Visit.Output (Fin n)))) (Q H : ℕ)
    (hc : V.batch u.paid W a ∈ S)
    (hq : V.charge u.paid W a ≤ Q) (hb : V.lengthBits a ≤ H)
    (ha : Setup.Offer.height S Q H n ≤ M.bound)
    (save : out₀ → C g) (relevant : ι → Prop)
    (ht : V.charge u.paid W a + V.lengthBits a + 1 ≤ n^50)
    (price : (V.charge u.paid W a : ℝ) ≤ amount + Refresh.reserved f)
    (hd : V.error + V.exposure a ≤ failure n)
    (hg : ∀ i, 0 < u.weight i → relevant i → V.accurateBefore (π.sample i).val a)
    (handle : ∀ (v : Desk T G ι C) (z : out₀),
      v.positive → u.paid ⊆ v.paid → (∀ i, 0 < v.weight i → 0 < u.weight i) →
      V.Receipt W M v.paid z →
      (∀ i, 0 < v.weight i → (relevant i → V.Good (π.sample i).val (V.record z.1.1) z.1.2) ∧
        z.2.eval (π.sample i).val = z.1.2.cost (π.sample i).val) →
      L.holds v b E (Refresh.updated b E f hu K R.center.checked (save z))) :
    ∃ w : Refresh.CachePlan ι B M (C g), R.bought w := by
  obtain ⟨r,hr⟩ := R.reply_ordinary
  obtain ⟨reader⟩ := hv.batch_reader rate hs S Q H hc hq hb ha (x := π.sample)
    (ν := ordinary u hu) (M := M) r hr
  have hm (i : ι) := (mem_ordinary u hu i).mpr
  refine R.read_ticket_stock B reader save (V.guard π.sample relevant) ht price hm ?_ ?_
  · intro i hi
    exact hv.batch_failure rate hs reader (hm i hi) (by unfold failure; positivity)
      hd (hg i hi)
  intro v z hv' hp hu' hz hu''
  obtain ⟨paid,he⟩ := Visit.receipt (V := V) (M := M) hz
  exact handle v z hv' hp hu' paid (fun i hi =>
    Visit.receipt_ok (V := V) (x := π.sample) (relevant := relevant) (i := i)
      (z := z) he (hu'' i hi))

end
end SFM.Prior.Control.Station
