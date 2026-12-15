module

public import SFM.InternalPriceEndpoints
public import SFM.InternalPriceExchange

/-!
# Realizing the two-stage exchange draw

A selector names a site or chooses a null outcome. Only the selected
site incurs a local reading. The paid prefixes may depend on all
earlier records through the selected site. The conditional law of the
outer selection may depend on the table.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels Transfer FiniteMenu FiniteMenu.Simulation MeasuredSample
  Slab RestrictionAudit
open scoped Classical
noncomputable section

variable {α β γ K : Type} [Fintype K]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [LinearOrder γ] (ρ : Labels α β) (r : β ↪ γ)
  {F G : Finset (Form (Finset α))} {m d b : ℕ} {h : List (Finset α)}

theorem exchange_policy (hf : G ⊆ F) (hm : AllowsPairs G F β)
    (q : K → Site β)
    (ha : ∀ j, Local.family α ↥(q j).A ⊆ G)
    (hb : ∀ j, Local.family α ↥(q j).B ⊆ G)
    (hz : FiniteMenu.const 0 ∈ G) (hpos : 1 ≤ m)
    (hsize : ∀ j, (q j).A.card ≤ m ∧ (q j).B.card ≤ m)
    (first : Tree (menu F) (Option K) h d b) :
    ∃ t : Tree (menu F) (Exchange K β) h (1 + 144 * m ^ 4 + d)
        (Fintype.card β + Fintype.card β + b),
      ∀ (x : Finset α → ℝ) (hx : IsSubmodular x) (B : Batch β K),
        B.sites = q →
        (∀ g, payoff (menu F) x g first = ∑ i, B.weights.prob i * g i) →
        ∀ g, payoff (menu F) x g t =
          ∑ i, B.prob r (RestrictionAudit.table ρ x) (submodular ρ hx) i * g i := by
  choose k hk using fun j => (q j).policy ρ r hf hm (ha j) (hb j) hz
  have hd (j : K) : 0 + 1 + (q j).depth ≤ 1 + 144 * m ^ 4 :=
    Nat.add_le_add_left ((q j).depth_le hpos (hsize j).1 (hsize j).2) _
  let next : (l : Log (menu F)) → Option K →
      Tree (menu F) (Exchange K β) (addresses h l) (1 + 144 * m ^ 4)
        (Fintype.card β + Fintype.card β) :=
    fun l z => match z with
    | none => .output none
    | some j => report (fun i => some (j, i))
        (widen (k j (addresses h l)) (hd j) le_rfl)
  refine ⟨MeasuredSample.bind first next, ?_⟩
  intro x hx B hq hw g
  let val : Option K → ℝ
    | none => g none
    | some j => ∑ i, ((q j).endpoints r (RestrictionAudit.table ρ x) (submodular ρ hx)).prob i *
        g (some (j, i))
  have hn (l : Log (menu F)) (z : Option K) :
      payoff (menu F) x g (next l z) = val z := by
    cases z with
    | none => rfl
    | some j =>
      change payoff _ _ _ (report _ (widen _ (hd j) _)) = _
      rw [payoff_report, payoff_widen]
      exact hk j (addresses h l) x hx _
  rw [payoff_bind _ x g first next val hn, hw]
  conv_lhs => rw [Fintype.sum_option]
  conv_rhs => rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Batch.prob, val, hq, Weights.prob, mul_sum, mul_assoc]

end
end SFM.InternalPrice
