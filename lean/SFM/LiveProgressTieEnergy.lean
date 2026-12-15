module

public import SFM.LiveProgressTies
public import SFM.PriceTransportTie

/-!
# Expected charge of all exact ties on the common physical mesh

The phase law restricted to a tie is inherited from the law on
all atoms. No independent shift is chosen for a tie.
-/

@[expose] public section
namespace SFM.LiveProgress.Ties
open Finset Widths Folds SignBase Competitor PriceTransport SlabSlack
noncomputable section

variable {ι W Z : Type*} {c : W → ℝ} (q : ι → ℝ) (z : Z → ι → ℝ)

def restricted (x : ℝ) := score (fun k => z k ∘ labels q x) (q ∘ labels q x)

theorem value (x : ℝ) (a : Option (Bool × Z)) (i : Block q x) :
    restricted q z x a i = score z q a i := by
  rcases a with _ | ⟨b,k⟩
  · rfl
  · cases b <;> rfl

variable {μ : Law ℝ} {N n : ℕ}

theorem phases (p : Mesh.Phases μ (score z q) N) (x : ℝ) :
    Mesh.Phases μ (restricted q z x) N := by
  refine ⟨p.range, fun n hn a i => ?_⟩
  have he : Mesh.normScore (restricted q z x a) i = Mesh.normScore (score z q a) i.val := by
    simp only [Mesh.normScore, Mesh.normalize, Pi.smul_apply, value]
  rw [he]
  exact p.exact n hn a i

variable [Fintype ι] [DecidableEq ι] [Fintype Z] [Fintype W] (f : Finset ι → ℝ)

def energy (c : W → ℝ) (n : ℕ) (t : ℝ) :=
  ∑ k, ∑ j, cutWidth (minor (labels q (c k)) f (above q (c k)))
    (Mesh.allMasks (restricted q z (c k)) n t j)

theorem expected (hc : Function.Injective c) (hf : IsSubmodular f) (he : f ∅ = 0)
    (h : ∀ a i, -2 ≤ score z q a i ∧ score z q a i ≤ 2)
    (p : Mesh.Phases μ (score z q) N) (hn : n ≤ N) :
    Mesh.scale n * μ.mean (energy q z f c n) ≤ 2 * ∑ k, centeredWidth f q (z k) := by
  unfold energy
  rw [Mesh.expected]
  apply le_trans _ (mul_le_mul_of_nonneg_left (widths hc hf he q z) zero_le_two)
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun k _ => ?_)
  have hb (a i) : -2 ≤ restricted q z (c k) a i ∧ restricted q z (c k) a i ≤ 2 := by
    rw [value]
    exact h a i
  exact Mesh.tie_widths (q ∘ labels q (c k)) (fun u => z u ∘ labels q (c k))
    (c := c k) (fun i => i.property) hb (phases q z p _) hn (minor_empty _ _ _)

end
end SFM.LiveProgress.Ties
