module

public import Sketch.Pass
public import Sketch.Repeat
public import Sketch.Scales
public import Sketch.Hard
public import Sketch.Moment

/-!
Simultaneous approximation by additive prices. For J positive, taking
K just above sqrt(n/J) gives distortion at most 8K and a list of
polynomial length times 2^J. Only rational inequalities are used.
-/

@[expose] public section
namespace Sketch
open Finset
open scoped Classical
noncomputable section

theorem monotone_sketch {ι : Type} (f : Fee ι) (V : Finset ι) (K : ℚ) (J : ℕ)
    (hK : 1 ≤ K) (hJ : 1 ≤ J) (hn : (V.card : ℚ) ≤ K * K * J) :
    ∃ C : Finset (Vec ι),
      C.card ≤ 1 + V.card * V.card * ((V.card + 1) * (3 * 2^J) * V.card) ∧
      (∀ a ∈ C, Valid f a) ∧
      ∀ S ⊆ V, ∃ a ∈ C, f.val S ≤ 8 * K * price a S := by
  apply combine_thresholds f V K hK
  intro T hT
  let p : Params := ⟨K, J, T, hK, hJ, hT⟩
  exact threshold_repeat f V p (one_pass p f V hn)

open Lower

/-- At budget 2^J, even separate success on each held-out set requires
distortion at least K/6 on K²J points. The witness is a rank function. -/
theorem monotone_sketch_lower {J K : ℕ} (hj : 1 ≤ J) (hk : 1 ≤ K)
    {D : ℚ} (hd : 0 ≤ D) (hsmall : 6*D < K)
    {α : Type} [Fintype α] [Nonempty α]
    (P : α → Learner (Point (K*J) K)) :
    ∃ r : Finset (Point (K*J) K) → ℕ, IsRank r ∧
      ∃ S, 3 * (Successful P r (2^J) D S).card < 2 * Fintype.card α := by
  exact from_moment hj hk (fun X hx => marked_moment hk X hx) hd hsmall P

end
end Sketch
