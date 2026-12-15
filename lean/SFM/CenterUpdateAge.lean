module

public import SFM.CenterUpdateMovement

/-!
# Keeping one center between resets

The old and new visits may use different hidden events and probability
laws. Only the stored joint probabilities are compared. The short-pair
estimate permits a fresh collection of small support bundles, and the
long-pair estimate goes back to the birth geometry.
-/

@[expose] public section
namespace SFM.CenterUpdate

open Finset
open scoped Classical
noncomputable section

variable {α ι Ω Ω' Ω'' : Type*} [Fintype ι]
  [Fintype Ω] [Fintype Ω'] [Fintype Ω'']

/-- The endpoint test pays for the drift after an update. -/
theorem stable_endpoint {x y z b ε : ℝ} (hx : 0 ≤ x ∧ x ≤ 1)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hb : 0 ≤ b) (hbe : 256 * b ≤ ε)
    (h : |y - x| ≤ ε * radius x) (hs : |z - y| ≤ 8 * b * min y (1 - y)) :
    |z - x| ≤ 2 * ε * radius x := by
  have hn := radius_nonneg hx
  have h₁ : min y (1 - y) ≤ 17 * radius x := by
    have hr := (abs_sub_le_iff.mp (radius_lip y x)).1
    unfold radius at *
    linarith only [hr, h, mul_le_mul_of_nonneg_right he' hn]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hb)
  have h₃ := mul_le_mul_of_nonneg_right hbe hn
  linarith only [abs_sub_le z y x, h, hs, h₂, h₃, mul_nonneg he hn]

/-- All data left unchanged by an installation that does not reset.
For every high scale even the exterior set stays the same. -/
structure Continues (G H : Geometry α ι) (b : ℝ) : Prop where
  base : G.base = H.base
  raw : G.raw = H.raw
  factor : G.factor = H.factor
  outside : ∀ k, b < G.factor k → G.outside k = H.outside k

namespace Visit

variable (u : Visit α Ω'') (w : Visit α Ω') (v : Visit α Ω)
    (Z : Finset α) (G H : Geometry α ι) {R b ε U : ℝ}

/-- The center chosen at visit w remains valid at visit v if no
probability watch fires. The conclusion concerns the original vector. -/
theorem keep {lo hi : α} (hw : w.Ends lo hi) (hv : v.Ends lo hi)
    (hw' : 1 - w.z ≤ R) (hv' : 1 - v.z ≤ R) (hR : R ≤ b)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hbe : 256 * b ≤ ε)
    (hs : w.Stored v b) (hg : G.raw = w.raw) (ha : Continues G H b)
    (hsep : (v.snapshot u Z hv').Separation H ε b U)
    (hd : (v.snapshot u Z hv').DriftBound H ε)
    {c : α → ℝ} (hc : (w.snapshot u Z hw').Correct G ε c) :
    (v.snapshot u Z hv').Correct H (2 * ε) c := by
  have hb := ((sub_nonneg.mpr w.zle).trans hw').trans hR
  have ht : (v.snapshot u Z hv').Trial c := ⟨hc.range, hc.nearby, hc.fixed⟩
  refine Snapshot.correct_of_direct _ ht (fun i => ?_) (fun i j => ?_)
  · exact stable_endpoint (hc.range i) he he' hb hbe (hc.endpoint i)
      (w.stored_edges v hw hv (hw'.trans hR) (hv'.trans hR) hs i)
  · have hn := (H.pseudo c).nonneg i j
    rcases le_or_gt (H.raw i j) U with hl | hl
    · have hh := hsep.short i j hl
      have hb' : b * G.raw i j ≤ G.base i j := by
        rw [ha.base, ha.raw]
        linarith only [hh, mul_le_mul_of_nonneg_right he' (H.base_pseudo.nonneg i j),
          mul_nonneg hb (H.raw_pseudo.nonneg i j)]
      have same := G.stable_short H ha.base ha.raw ha.factor ha.outside c hb'
      have h₀ : |(w.q i - c i) - (w.q j - c j)| ≤ ε * H.metric c i j :=
        (hc.direct he i j).trans (mul_le_mul_of_nonneg_left same he)
      have h₁ := w.stored_contrast v (hw'.trans hR) (hv'.trans hR) hs i j
      rw [← hg, ha.raw] at h₁
      have hb'' : H.base i j ≤ H.metric c i j :=
        (le_add_of_nonneg_right (by positivity)).trans (H.base_le c i j)
      have h₂ : |(v.q i - v.q j) - (w.q i - w.q j)| ≤ ε * H.metric c i j := by
        linarith only [h₁, hh, mul_nonneg hb (H.raw_pseudo.nonneg i j),
          mul_le_mul_of_nonneg_left hb'' he]
      change |(v.q i - c i) - (v.q j - c j)| ≤ 2 * ε * H.metric c i j
      rw [sub_sub_sub_comm]
      rw [sub_sub_sub_comm] at h₀
      linarith only [abs_sub_le (v.q i - v.q j) (w.q i - w.q j) (c i - c j), h₀, h₂]
    · exact ((v.snapshot u Z hv').long_pair H ε ht he hd (hsep.long i j hl)).trans
        (mul_le_mul_of_nonneg_right (by linarith only [he]) hn)

end Visit
end
end SFM.CenterUpdate
