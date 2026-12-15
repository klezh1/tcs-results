module

public import SFM.InternalPriceReferencePolicy
public import SFM.InternalPriceExchangePolicy
public import SFM.FiniteMenuGlobal

/-!
# Both internal tests inside the common finite menu

Use the original ground set for every query. The physical size n bounds
the cardinalities of local label types, while a public bound on the
number of slabs is enough for the outer lottery.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels Transfer FiniteMenu FiniteMenu.Simulation MeasuredSample
  Slab RestrictionAudit
open scoped Classical
noncomputable section

variable {n : ℕ} {β γ ι σ K : Type} [Fintype β] [DecidableEq β]
  [LinearOrder γ] (ρ : Labels (Fin n) β) (r : β ↪ γ)
  (P : Global n) (hn : Fintype.card β ≤ n)
  {m d b : ℕ} {h : List (Finset (Fin n))}

include hn

theorem global_atom (C : Finset β) : Local.family (Fin n) ↥C ⊆ P.measured := by
  refine P.family ?_
  rw [Fintype.card_coe]
  exact (card_le_univ C).trans hn

theorem global_reference [Fintype ι] [DecidableEq ι] [Fintype σ]
    (D : Layout β ι σ) (hσ : Fintype.card σ ≤ P.bound)
    (a : σ → Form (Finset (Fin n))) (ha : ∀ s, a s ∈ P.measured)
    (hs : ∀ s, (a s).Supported h) (hm : ∀ s, (D.region s).card ≤ m) :
    ∃ t : Tree P.observation (Reference σ β) h (1 + 36 * m ^ 4)
        (Fintype.card β + 1 + Fintype.card σ),
      ∀ (x : Finset (Fin n) → ℝ) (v : Visit D r), IsSubmodular x →
        v.f = RestrictionAudit.table ρ x → (∀ s, (a s).eval x = v.allowance s) →
        ∀ g : Reference σ β → ℝ, payoff P.observation x g t = ∑ i, refProb v i * g i :=
  reference_policy ρ r D P.measured_in (P.absolute_menu (Subset.refl _) (hn.trans P.ground_le))
    (fun _ _ _ => global_atom P hn _) P.zero_in a (P.amounts ha hσ)
    (fun s => P.double (ha s)) hs hm

theorem global_exchange [Fintype K]
    (q : K → Site β) (hpos : 1 ≤ m)
    (hsize : ∀ j, (q j).A.card ≤ m ∧ (q j).B.card ≤ m)
    (first : Tree P.observation (Option K) h d b) :
    ∃ t : Tree P.observation (Exchange K β) h (1 + 144 * m ^ 4 + d)
        (Fintype.card β + Fintype.card β + b),
      ∀ (x : Finset (Fin n) → ℝ) (hx : IsSubmodular x) (B : Batch β K),
        B.sites = q →
        (∀ g, payoff P.observation x g first = ∑ i, B.weights.prob i * g i) →
        ∀ g, payoff P.observation x g t =
          ∑ i, B.prob r (RestrictionAudit.table ρ x) (submodular ρ hx) i * g i :=
  exchange_policy ρ r P.measured_in
    (fun u => P.exchange (Subset.refl _) hn u.early u.late) q
    (fun _ => global_atom P hn _) (fun _ => global_atom P hn _)
    P.zero_in hpos hsize first

end
end SFM.InternalPrice
