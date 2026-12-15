module

public import SFM.InternalPriceReader

/-!
# Constructing readers from the common physical launch

A local label table is the restriction of the original submodular
table. Only the slab allowances and one scalar per selectable site
are needed at launch. All four price bases of an exchange are deferred
until the selector has returned that site.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels FiniteMenu MeasuredSample Slab SlabSlack RestrictionAudit
open scoped Classical
noncomputable section

variable {n : ℕ} {β γ ι σ Ω J K : Type}
  [Fintype β] [DecidableEq β]
  [Fintype ι] [DecidableEq ι] [Fintype σ] [LinearOrder γ]
  (ρ : Labels (Fin n) β) {r : β ↪ γ} {D : Layout β ι σ} {s : Scale ι}
  {m q b : ℕ} {h : List (Finset (Fin n))}
  (P : Global n) (hn : Fintype.card β ≤ n)
  (H : Family D r s Ω J) (x : Ω → Input n)
  (hx : ∀ o ∈ H.ν.support, (H.V o).f = RestrictionAudit.table ρ (x o).val)

include hn hx

theorem reference_reader (hσ : Fintype.card σ ≤ P.bound)
    (a : σ → Form (Finset (Fin n))) (ha : ∀ z, a z ∈ step P.measured P.numbers)
    (hs : ∀ z, (a z).Supported h)
    (he : ∀ o ∈ H.ν.support, ∀ z, (a z).eval (x o).val = (H.V o).allowance z)
    (hm : ∀ z, (D.region z).card ≤ m) :
    Nonempty (Reader P x h (signedRef r H) (1 + 36 * m ^ 4)
        (Fintype.card β + 1 + Fintype.card σ)) := by
  obtain ⟨t, ht⟩ := signed_reference ρ r P hn H hσ a ha hs hm
  exact ⟨⟨t, fun o ho => ht _ o (x o).property (hx o ho) (he o ho),
    reference_printed P H (fun o => (x o).val) hσ a ha hs he⟩⟩

theorem exchange_reader [Fintype K] (B : Ω → Batch β K)
    (a : K → Form (Finset (Fin n))) (ha : ∀ j, a j ∈ P.sums)
    (hs : ∀ j, (a j).Supported h)
    (he : ∀ o ∈ H.ν.support, ∀ j, (a j).eval (x o).val = (B o).scalar j)
    (loc : K → Site β) (hpos : 1 ≤ m)
    (hsize : ∀ j, (loc j).A.card ≤ m ∧ (loc j).B.card ≤ m)
    (hloc : ∀ o ∈ H.ν.support, (B o).sites = loc)
    (first : Tree P.observation (Option K) h q b)
    (hw : ∀ o ∈ H.ν.support, ∀ g, FiniteMenu.Simulation.payoff P.observation (x o).val g first =
      ∑ i, (B o).weights.prob i * g i) :
    Nonempty (Reader P x h (exchange H B) (1 + 144 * m ^ 4 + q)
        (Fintype.card β + Fintype.card β + b)) := by
  obtain ⟨t, ht⟩ := global_exchange ρ r P hn loc hpos hsize first
  refine ⟨⟨t, ?_, exchange_printed P H B (fun o => (x o).val) a ha hs he⟩⟩
  intro o ho g
  have hprice := ht (x o).val (x o).property (B o) (hloc o ho) (hw o ho) g
  exact hprice.trans (sum_congr rfl fun i _ => by
    rcases i with _ | ⟨j, _ | ⟨u,v⟩⟩ <;>
      simp only [exchange, Batch.prob, Weights.prob, Site.endpoints, hx o ho])

end
end SFM.InternalPrice
