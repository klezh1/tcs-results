module

public import SFM.InternalPriceSlab

/-!
# Realizing the reference draw in the finite menu

The first sampler uses only previously supported measurements of the
slab allowances. A second sampler reads exactly the chosen slab at its
actual prefixes. For every input realizing the measurements, the output
of the policy has the complete reference law, including both empty
outcomes. The charged depth depends on the size of just one slab.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels Transfer FiniteMenu FiniteMenu.Simulation MeasuredSample
  Slab RestrictionAudit
open scoped Classical
noncomputable section

variable {α β γ ι σ : Type}
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype ι] [DecidableEq ι] [Fintype σ] [LinearOrder γ]
  (ρ : Labels α β) (r : β ↪ γ) (D : Layout β ι σ)
  {F G : Finset (Form (Finset α))} {m : ℕ} {h : List (Finset α)}

def twice {Q : Type} (f : Form Q) := f.combine f 1 1

theorem reference_policy (hf : G ⊆ F) (hl : absoluteMenu G β ⊆ F)
    (hg : ∀ s, ∀ i ∈ D.atoms s, Local.family α ↥(D.A i) ⊆ G)
    (hz : FiniteMenu.const 0 ∈ G) (a : σ → Form (Finset α))
    (ha : masses a ⊆ F) (hb : ∀ s, twice (a s) ∈ F)
    (hs : ∀ s, (a s).Supported h) (hm : ∀ s, (D.region s).card ≤ m) :
    ∃ t : Tree (menu F) (Reference σ β) h (1 + 36 * m ^ 4)
        (Fintype.card β + 1 + Fintype.card σ),
      ∀ (x : Finset α → ℝ) (v : Visit D r), IsSubmodular x →
        v.f = RestrictionAudit.table ρ x → (∀ s, (a s).eval x = v.allowance s) →
        ∀ g : Reference σ β → ℝ, payoff (menu F) x g t = ∑ i, refProb v i * g i := by
  choose k hk using fun s => localPolicy ρ r D s hf hl (hg s) hz (twice (a s)) (hb s)
  let first := FiniteMenu.sample a F ha hs
  have hsize (s : σ) : 0 + 1 + 36 * (D.region s).card ^ 4 ≤ 1 + 36 * m ^ 4 :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hm s) 4)) _
  let next : (l : Log (menu F)) → Option σ →
      Tree (menu F) (Reference σ β) (addresses h l) (1 + 36 * m ^ 4) (Fintype.card β + 1) :=
    fun l z => match z with
    | none => .output none
    | some s => report (fun i => some (s, i))
        (widen (k s (addresses h l)) (hsize s) le_rfl)
  refine ⟨MeasuredSample.bind (d := 1 + 36 * m ^ 4) (q := 0) first next, ?_⟩
  intro x v hx hv he g
  let val : Option σ → ℝ
    | none => g none
    | some s => ∑ i, (coordWeights v s).prob i * g (some (s, i))
  have hn (l : Log (menu F)) (z : Option σ) :
      payoff (menu F) x g (next l z) = val z := by
    cases z with
    | none => rfl
    | some s =>
      change payoff _ _ _ (report _ (widen _ (hsize s) _)) = _
      rw [payoff_report, payoff_widen]
      have has := support_mono (hs s) (fun q hq => mem_addresses hq l)
      exact hk s (addresses h l) x v hx hv (Form.combine_supported has has _ _)
        (by simp [twice, Form.eval_combine, he, two_mul]) _
  rw [payoff_bind _ x g first next val hn]
  have hp (s : σ) : 0 ≤ (a s).eval x := (he s).symm ▸ v.allowance_nonneg s
  have hw (s : σ) :
      (slabWeights v).mass s = (a s).eval x / ∑ z, (a z).eval x := by
    simp only [he, slabWeights, Visit.slabProb, Visit.total]
  rw [ordinary_payoff a ha hs x hp (slabWeights v) hw]
  conv_lhs => rw [Fintype.sum_option]
  conv_rhs => rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [val, refProb, Weights.prob, slabWeights, mul_sum, mul_assoc]

end
end SFM.InternalPrice
