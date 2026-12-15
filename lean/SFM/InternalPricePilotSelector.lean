module

public import SFM.InternalPricePilotForms
public import SFM.InternalPricePilotPolicy

/-!
# Physical selection of a site from all activated ledgers

A supported capped lottery chooses one pass. A single bisection then
returns the actual prefix and both atom labels. Every affine form at
launch is already supported. The charged depth is independent of the
number of windows, pilots, sites and activation patterns.
-/

@[expose] public section
namespace SFM.InternalPrice.PilotRoute.Setup
open Finset Kernels FiniteMenu FiniteMenu.Simulation FiniteMenu.Catalogue MeasuredSample
open scoped Classical
noncomputable section

variable {n m : ℕ} {ι W : Type} [DecidableEq ι] [Fintype ι]
  [Fintype W] {S : Setup (Fin m) ι W} {G : Global n} {paid : List (Addr n)}
  {A : ι → Finset (Fin m)} {ρ : RestrictionAudit.Labels (Fin n) (Fin m)}
  (R : S.Record A (RestrictionAudit.expand ρ) G paid)

def bits (S : Setup (Fin m) ι W) := depth ι + (Fintype.card S.Address + 1)

variable (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))

include R ha

omit [DecidableEq ι] [Fintype ι] in
theorem Record.first (x : Addr n → ℝ) (hx : IsSubmodular x) (g : Option S.Address → ℝ) :
    payoff G.observation x g (InternalPrice.capped R.mass R.bound R.mass_menu
      (G.aggregate_in (G.sums_in R.bound_mem)) R.mass_paid R.bound_paid) =
      ∑ j, (S.odds A (RestrictionAudit.table ρ x) ha
        (RestrictionAudit.submodular ρ hx)).prob j * g j := by
  let f := RestrictionAudit.table ρ x
  have hf : IsSubmodular f := RestrictionAudit.submodular ρ hx
  have he (j) : (R.mass j).eval x = S.weight A f j :=
    R.mass_eval j x (x (RestrictionAudit.expand ρ ∅))
  have hb : R.bound.eval x = S.scalar A f :=
    R.bound_eval x (x (RestrictionAudit.expand ρ ∅))
  refine capped_payoff _ _ _ _ _ _ _ (fun j => (he j).symm ▸ S.nn A f ha hf j)
    (S.odds A f ha hf) ?_ g
  intro j
  simp only [he,hb,ite_eq_right (not_lt.mpr (S.budget A f ha hf))]
  rfl

theorem Record.selector (hm : m ≤ n) (ho : RestrictionAudit.expand ρ ∅ ∈ paid) :
    ∃ p : Tree G.observation (Option (Key (Fin m) ι)) paid (calls ι) S.bits,
      ∀ x, ∀ hx : IsSubmodular x, ∀ g, payoff G.observation x g p =
        ∑ j, (S.odds A (RestrictionAudit.table ρ x) ha
          (RestrictionAudit.submodular ρ hx)).prob j *
            S.reward A (RestrictionAudit.table ρ x) g j := by
  let first := InternalPrice.capped R.mass R.bound R.mass_menu
    (G.aggregate_in (G.sums_in R.bound_mem)) R.mass_paid R.bound_paid
  choose t ht using fun (l : Log G.observation) (j : S.Address) =>
    (S.readAt j).physical G hm ρ A (S.valid j) ha (mem_addresses ho l)
  let next : (l : Log G.observation) → Option S.Address →
      Tree G.observation (Option (Key (Fin m) ι)) (addresses paid l) (calls ι) (depth ι) :=
    fun l z => z.elim (.output none) (t l)
  refine ⟨MeasuredSample.bind (d := calls ι) (q := 0) first next, ?_⟩
  intro x hx g
  let v := S.reward A (RestrictionAudit.table ρ x) g
  have hn (l : Log G.observation) (z : Option S.Address) :
      payoff G.observation x g (next l z) = v z := by
    cases z with
    | none => rfl
    | some j => exact ht l j x hx g
  exact (payoff_bind _ x g first next v hn).trans (R.first ha x hx v)

end
end SFM.InternalPrice.PilotRoute.Setup
