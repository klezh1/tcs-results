module

public import SFM.InternalPriceMarked
public import SFM.InternalPriceGlobal
public import SFM.InternalPriceTag

/-!
# The complete signed reference in the common menu

Attach a single bit to each returned branch, using the actual selected
coordinate's price sign. The branch still reads at most one slab. A
fixed default bit is used for either kind of empty return.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels Transfer FiniteMenu FiniteMenu.Simulation MeasuredSample
  Slab SlabSlack RestrictionAudit
open scoped Classical
noncomputable section

variable {n : ℕ} {β γ ι σ Ω J : Type}
  [Fintype β] [DecidableEq β]
  [Fintype ι] [DecidableEq ι] [Fintype σ] [LinearOrder γ]
  (ρ : Labels (Fin n) β) (r : β ↪ γ) {D : Layout β ι σ} {s : Scale ι}
  {m : ℕ} {h : List (Finset (Fin n))}

def refBit (v : Visit D r) : Reference σ β → Bool
  | some (_, some i) => decide (0 ≤ v.b i)
  | _ => false

def signedRef (H : Family D r s Ω J) :=
  (reference H).tagged (fun o => refBit r (H.V o))

theorem signed_reference (P : Global n) (hn : Fintype.card β ≤ n)
    (H : Family D r s Ω J) (hσ : Fintype.card σ ≤ P.bound)
    (a : σ → Form (Finset (Fin n))) (ha : ∀ z, a z ∈ step P.measured P.numbers)
    (hs : ∀ z, (a z).Supported h) (hm : ∀ z, (D.region z).card ≤ m) :
    ∃ t : Tree P.observation (Reference σ β × Bool) h (1 + 36 * m ^ 4)
        (Fintype.card β + 1 + Fintype.card σ),
      ∀ (x : Finset (Fin n) → ℝ) (o : Ω), IsSubmodular x →
        (H.V o).f = RestrictionAudit.table ρ x → (∀ z, (a z).eval x = (H.V o).allowance z) →
        ∀ g, payoff P.observation x g t = ∑ i, (signedRef r H).prob o i * g i := by
  have hdouble (z : σ) : twice (a z) ∈ P.target := by
    have hz := subset_totals _ P.bound (ha z)
    exact P.aggregate_in (expand_mono P.sums P.numbers (Nat.succ_pos _ : 1 ≤ P.bound)
      (mem_step hz hz P.one P.one))
  choose k hk using fun z => marked_policy ρ r D z P.measured_in
    (P.absolute_menu (Subset.refl _) (hn.trans P.ground_le))
    (fun _ _ => global_atom P hn _) P.zero_in (twice (a z)) (hdouble z)
  let first := FiniteMenu.sample a P.target (P.mass_menu ha hσ) hs
  have hsize (z : σ) : 0 + 1 + 36 * (D.region z).card ^ 4 ≤ 1 + 36 * m ^ 4 :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hm z) 4)) _
  let next : (l : Log (menu P.target)) → Option σ →
      Tree (menu P.target) (Reference σ β × Bool) (addresses h l)
        (1 + 36 * m ^ 4) (Fintype.card β + 1) :=
    fun l z => match z with
    | none => .output (none, false)
    | some i => report (fun j => (some (i, j.1), j.2))
        (widen (k i (addresses h l)) (hsize i) le_rfl)
  refine ⟨MeasuredSample.bind (d := 1 + 36 * m ^ 4) (q := 0) first next, ?_⟩
  intro x o hx hv he g
  let v := H.V o
  let val : Option σ → ℝ
    | none => g (none, false)
    | some z => ∑ i, (coordWeights v z).prob i * g (some (z, i), refBit r v (some (z, i)))
  have hn' (l : Log (menu P.target)) (z : Option σ) :
      payoff (menu P.target) x g (next l z) = val z := by
    cases z with
    | none => rfl
    | some z =>
      change payoff _ _ _ (report _ (widen _ (hsize z) _)) = _
      rw [payoff_report, payoff_widen]
      have has := support_mono (hs z) (fun q hq => mem_addresses hq l)
      rw [hk z (addresses h l) x v hx hv (Form.combine_supported has has _ _)
        (by simp [twice, Form.eval_combine, he, two_mul, v])]
      apply sum_congr rfl
      intro i _
      cases i <;> rfl
  unfold Global.observation signedRef
  rw [payoff_bind _ x g first next val hn', Draw.tagged_mean]
  have hp (z : σ) : 0 ≤ (a z).eval x := (he z).symm ▸ v.allowance_nonneg z
  have hw (z : σ) :
      (slabWeights v).mass z = (a z).eval x / ∑ i, (a i).eval x := by
    simp only [he, slabWeights, Visit.slabProb, Visit.total, v]
  rw [ordinary_payoff a (P.mass_menu ha hσ) hs x hp (slabWeights v) hw]
  conv_lhs => rw [Fintype.sum_option]
  conv_rhs => rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [val, reference, refProb, Weights.prob, slabWeights, refBit, mul_sum, mul_assoc, v]

end
end SFM.InternalPrice
