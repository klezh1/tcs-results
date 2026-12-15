module

public import SFM.RepairTieEstimate

/-!
# Expected charge of the actual tie samples

All ties use the same physical phase, including after projection
onto a new quotient. The measured sum is bounded by the exact
energy charged in the price sampler.
-/

@[expose] public section
namespace SFM.Repair.Tie

open Finset MeasuredSample Phases Phases.Scores Competitor LiveProgress Ties SlabSlack
open scoped Classical
noncomputable section

variable {α β γ ι Z W : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq ι] [LinearOrder γ]
    {p : α → ℕ} {p' : ι → ℕ} {z : Z → α → ℝ} {z' : Z → ι → ℝ}
    {g : α → α} {o : α → Option ι} {T n N : ℕ} {θ δ : ℝ}
    {proj : Finset α → Finset β} {f : Table β}

omit [Fintype β] [Fintype ι] [Fintype Z] in
theorem quotient_submodular (s : Scores α (Signs Z)) (T : ℕ) (o : α → Option ι)
    (hf : IsSubmodular (f ∘ proj)) : IsSubmodular (quotient s T o proj f) := by
  intro U V
  have hh := lift_submodular s T o hf U V
  simp only [Function.comp_apply] at hh
  simp only [quotient]
  linarith only [hh]

variable [Fintype W] (e : α ↪ γ) (w : W → ℕ)
    (hc : (ordered (2^n) δ p z).Collapse (ordered (2^n) δ p' z') T o)
    (hw : ∀ i, 0 < w i ∧ w i < T) (hδ : 0 < δ)
    (hg : ∀ a i, o a = some i → o (g a) = some i)
    (hs : (ordered (2^n) δ p z).Balanced) (hf : IsSubmodular (f ∘ proj))

def combined (e : α ↪ γ) (g : α → α) (s : Scores α (Signs Z)) (w : W → ℕ)
    (proj : Finset α → Finset β) (f : Table β) (θ : ℝ) :=
  ∑ i, price e g (live s θ (w i)) proj f

include hc hw hδ hg hs hf

theorem combined_price (hl : 0 ≤ θ) (hu : θ ≤ 1) :
    let s := ordered (2^n) δ p z
    let F := quotient s T o proj f
    combined e g s w proj f θ ≤ inflation α *
      energy (center δ p') z' F (tick δ ∘ w) n θ := by
  dsimp only
  rw [combined, energy, mul_sum]
  exact sum_le_sum fun i _ =>
    actual_price hc (hw i).1 (hw i).2 hδ hg e hs hl hu proj hf

theorem expected {μ : Law ℝ} (hi : Function.Injective w)
    (hm : ∀ a i, -2 ≤ score z' (center δ p') a i ∧ score z' (center δ p') a i ≤ 2)
    (hμ : PriceTransport.Mesh.Phases μ (score z' (center δ p')) N) (hn : n ≤ N) :
    let s := ordered (2^n) δ p z
    let F := quotient s T o proj f
    PriceTransport.Mesh.scale n * μ.mean (combined e g s w proj f) ≤
      inflation α * (2 * ∑ k, Widths.centeredWidth F (center δ p') (z' k)) := by
  let s := ordered (2^n) δ p z
  let F := quotient s T o proj f
  have ht : Function.Injective (tick δ ∘ w) := by
    intro i j he
    exact hi (Nat.cast_inj.mp (mul_right_cancel₀ hδ.ne' he))
  have hf' : IsSubmodular F := quotient_submodular _ _ _ hf
  have he : F ∅ = 0 := sub_self _
  have hb := Ties.expected _ z' F ht hf' he hm hμ hn
  have hbound : μ.mean (combined e g s w proj f) ≤
      μ.mean (fun u => inflation α * energy (center δ p') z' F (tick δ ∘ w) n u) :=
    μ.mono fun u hu =>
      combined_price e w hc hw hδ hg hs hf (hμ.range u hu).1.le (hμ.range u hu).2
  rw [μ.mean_mul] at hbound
  refine (mul_le_mul_of_nonneg_left hbound (PriceTransport.Mesh.scale_pos n).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (by unfold inflation Mesh.logFactor; positivity)

end
end SFM.Repair.Tie
