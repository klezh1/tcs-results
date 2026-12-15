module
public import SFM.SparseSceneCost
public import SFM.BaseFieldFactor
public import SFM.BaseFieldBuild

/-!
# Public key counts and the pilot score multiplier

The total calibrated score divides the transport part by the square
of the slot count per period. This count is a single dyadic integer
fixed before the input is restricted.
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField BaseField.Slots PriceTransport
noncomputable section

theorem depth_cover {n : ℕ} (hn : 0 < n) : n ≤ n^5 := by
  simpa only [pow_one] using Nat.pow_le_pow_right hn (show 1 ≤ 5 by decide)

theorem pitch_eq {A : ℕ} {u R : ℝ} (hu : 0 < u) (ha : 0 < A)
    (hh : u = R/(A:ℝ)) : R/u = (A:ℝ) := by
  rw [div_eq_iff hu.ne',hh,mul_div_cancel₀ _ (Nat.cast_pos.mpr ha).ne']

variable {α ι B Z Z' : Type} [DecidableEq α] [Fintype B] [DecidableEq B]
  [Fintype Z] [Nonempty Z] [Fintype Z'] [Nonempty Z'] {A : ℕ}
  {S : Scene α ι B Z} {P : Finset α} {l : List ι}

theorem group_bound (ha : 0 < A) (hu : S.u = S.h/A) :
    (S.keys.length:ℝ) ≤ 28 * mult Z * A :=
  S.key_count.trans_eq (congrArg (28 * mult Z * ·) (pitch_eq S.tracks.positive ha hu))

theorem pilot_bound {W : S.Witness Z'} {T : S.Design l}
    (hb : T.Built W P) (hs : S.Segment P l) (ho : S.Ordered l)
    {f : Finset α → ℝ} (hf : IsSubmodular f) {t : Instruction α ι → ℝ}
    (ht : T.good f t) (ha : 0 < A) (hu : S.u = S.h/A) :
    T.M f P t + T.L f t / (A:ℝ)^2 ≤ Scene.factor W (SceneScale.depth S.n) *
      (W.J f P l + S.residual f P l + S.h * Folds.gap (S.localTable f P l) S.F S.G) :=
  hb.quality hs ho hf ht
    (Nat.clog_mono_right 2 ((S.positions_le l).trans (hs.size.trans (depth_cover S.size))))
    (one_le_pow₀ (Nat.one_le_cast.mpr ha)) (Scene.keys_squared S
      (congrArg (· ^ 2) (pitch_eq S.tracks.positive ha hu)).le)

end
end SFM.Sparse
