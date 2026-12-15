module

public import SFM.RelativeGainSupport

/-!
# The orientation of a pair selected by the transcript

Work under the ordinary law throughout. The event includes the latent
retention bit. The entropy estimate controls the signed event in the joint
law before we divide by the probability of retention. This permits a
direct bound even when the posterior retention probability is zero.
-/

@[expose] public section
namespace SFM.SlabLocal
open Finset Resample Movement RelativeGain
open scoped Classical
noncomputable section

variable {A T L : Type*} {Z : L → Type*} [Fintype A]
  [Fintype L] [∀ l, Fintype (Z l)]
  (μ : Law A) (τ : A → T) (R : Records A L Z) (G : A → Prop)

theorem rate_bound {C : ℝ} (hc : 0 ≤ C)
    (hm : C * avg μ (spent μ τ R) ≤ 1 / 1024) :
    avg μ (fun a => rate (C * spent μ τ R a)) ≤ 1 / 8 := by
  have hn (a : A) : 0 ≤ C * spent μ τ R a := mul_nonneg hc (spent_nonneg μ τ R a)
  refine (avg_rate μ _ hn).trans ?_
  rw [avg_scale, rate]
  have h := Real.sqrt_le_sqrt hm
  have he : Real.sqrt (1 / 1024) = 1 / 32 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  linarith only [h, he, hm]

/-- The chosen event can change with the transcript, but not within a fiber. -/
def event (X Y : T → A → Bool) (a : A) :=
  oriented G (X (τ a)) (Y (τ a)) true a

theorem event_fiber (X Y : T → A → Bool) (a : A) :
    prob (kernel μ τ a) (event τ G X Y) =
      prob (kernel μ τ a) (oriented G (X (τ a)) (Y (τ a)) true) := by
  apply sum_congr rfl
  intro b _
  by_cases he : τ b = τ a
  · simp only [event, flag, he]
  · simp [kernel, he]

/-- Here γ is a lower bound on the conditional disagreement of each
eligible pair. Taking the retained average only after the ordinary-law
estimate avoids a union bound over possible winners. -/
theorem selected_bound (X Y : T → A → Bool) {C γ : ℝ}
    (hc : 0 ≤ C) (hg : 0 ≤ γ) (hz : 0 < prob μ.p G)
    (hm : C * avg μ (spent μ τ R) ≤ 1 / 1024)
    (hcov : ∀ t, LocalCover μ R G (X t) (Y t) C)
    (hl : ∀ t, γ * prob μ.p G ≤ gap G (X t) (Y t) μ.p)
    (ho : ∀ t, gap G (X t) (Y t) μ.p / 4 ≤ prob μ.p (oriented G (X t) (Y t) true)) :
    γ / 8 ≤ retained μ G (flag (event τ G X Y)) := by
  let j (a : A) := rate (C * spent μ τ R a)
  have hj : avg μ j ≤ 1 / 8 := rate_bound μ τ R hc hm
  have hk (a : A) : γ * prob μ.p G * (1 / 4 - j a) ≤
      prob (kernel μ τ a) (event τ G X Y) := by
    rcases le_total (1 / 4 - j a) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hg hz.le) h).trans
        (prob_nonneg (kernel_nonneg _ _ _) _)
    rw [event_fiber]
    have hrel := (abs_le.mp (joint_oriented μ τ R G (X (τ a)) (Y (τ a))
      (le_refl (spent μ τ R a)) (hcov (τ a)) true)).1
    refine (mul_le_mul_of_nonneg_right (hl (τ a)) h).trans ?_
    unfold j
    linarith only [hrel, ho (τ a)]
  have hbound := avg_mono μ (fun a _ => hk a)
  rw [avg_scale, avg_sub, avg_const, avg_prob] at hbound
  have hflag (a : A) : flag G a * flag (event τ G X Y) a = flag (event τ G X Y) a := by
    by_cases ha : G a
    · simp [flag, ha]
    · have he : ¬ event τ G X Y a := fun he => ha he.1
      simp [flag, he]
  rw [retained, le_div_iff₀' hz]
  simp_rw [hflag]
  change _ ≤ prob μ.p (event τ G X Y)
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hj (mul_nonneg hg hz.le)]) hbound

end
end SFM.SlabLocal
