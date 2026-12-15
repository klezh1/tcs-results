module

public import SFM.MeasuredSampleJoin

/-!
# A calibrated sampler for one count group
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh.Bin

open Finset PriceTransport
open scoped Classical
noncomputable section

variable {α ι β δ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    [LinearOrder β] [LinearOrder δ] (p : Bin α ι β δ) (d : ℕ) (a : Record (Option ι))
    {h : History α} {f : Table α} {n L J : ℕ} {C : ℝ}

def layerCost (ι : Type) [Fintype ι] (L J : ℕ) := max (sampleCost L J) (8 * depth ι + 4)

def layer (L J : ℕ) : Scalar α ι :=
  join (p.first d a L J) (p.second d) (p.erase d a L J) (p.adjust d)

def weight (L J : ℕ) (f : Table α) := p.first d a L J f + p.second d f

omit [LinearOrder β] [LinearOrder δ] in
theorem stored_le_first (u : Rate ι n L J C) (f : Table α) :
    p.stored d a f ≤ p.first d a L J f := by
  have hl : 1 ≤ (L : ℝ) := by exact_mod_cast u.levels
  have hj : 1 ≤ (J : ℝ) := by
    refine le_trans ?_ u.rounds
    exact one_le_mul_of_one_le_of_one_le hl (by linarith only [u.exponent])
  exact le_mul_of_one_le_left (saved_nonneg _ _ _ _)
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hl) (one_le_pow₀ hj))

variable {p d a}

theorem Prepared.left (hp : p.Prepared d h a) (u : Rate ι n L J C) :
    Piece h (sampleCost L J) (p.first d a L J) (p.erase d a L J) :=
  ⟨hp.first_measured _ _, fun f _ => p.first_nonneg d a _ _ f, hp.erase_paid u.enough J⟩

theorem Prepared.right (hp : p.Prepared d h a) :
    Piece h (8 * depth ι + 4) (p.second d) (p.adjust d) :=
  ⟨hp.second_measured, fun _ hf => p.second_nonneg d hf, hp.adjust_paid⟩

theorem Prepared.layer_paid (hp : p.Prepared d h a) (u : Rate ι n L J C) :
    Piece h (layerCost ι L J) (p.weight d a L J) (p.layer d a L J) :=
  (hp.left u).add hp.right

theorem Prepared.layer_moment (hp : p.Prepared d h a) (u : Rate ι n L J C)
    (hf : IsSubmodular f) (i : ι) :
    p.layer d a L J f (Bucket.value (p.weight d a L J f) i) =
      p.erase d a L J f (Bucket.value (p.first d a L J f) i) +
        (p.ideal d f i - p.goal d f i) := by
  rw [← p.adjust_exact d hf]
  exact (hp.left u).add_moment hp.right hf i

theorem Prepared.layer_error (hp : p.Prepared d h a) (u : Rate ι n L J C)
    (hf : IsSubmodular f) (ha : p.benchmark d f ≤ p.stored d a f) :
    (∑ i, |p.ideal d f i - p.layer d a L J f (Bucket.value (p.weight d a L J f) i)|) ≤
      (n : ℝ)^(-C) * p.weight d a L J f := by
  have hw : p.stored d a f ≤ p.weight d a L J f :=
    (p.stored_le_first d a u f).trans (le_add_of_nonneg_right (p.second_nonneg d hf))
  refine le_trans ?_ ((p.erase_error d a u hf ha).trans
    (mul_le_mul_of_nonneg_left hw (by positivity)))
  refine sum_le_sum fun i _ => ?_
  rw [hp.layer_moment u hf i, show p.ideal d f i -
    (p.erase d a L J f (Bucket.value (p.first d a L J f) i) + (p.ideal d f i - p.goal d f i)) =
      p.goal d f i - p.erase d a L J f (Bucket.value (p.first d a L J f) i) by ring]

end
end SFM.MeasuredSample.Mesh.Bin

