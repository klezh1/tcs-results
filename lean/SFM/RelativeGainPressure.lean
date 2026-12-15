module
public import SFM.RelativeGainProjection
public import SFM.PressureAssembly

/-!
# Passing the ordinary gain bound to a recorded permutation probe

The input prior is not first tilted by the sampled volume. The retained
law includes index repetitions and all the private randomness of the test.
To identify its posterior in a probe we compare the joint law of the
retained row and the full public transcript. This suffices even if the
auxiliary sample spaces of the two descriptions have different sizes.
-/

@[expose] public section
namespace SFM.RelativeGain
open Finset Real Resample Movement PressureAssembly
open scoped Classical
noncomputable section

variable {Ω Y O T U α : Type*} [Fintype Ω] [Fintype O] [Fintype T] [Fintype U] [Fintype Y]
  (μ : Law Ω) (τ : Ω → Y) (G : Ω → Prop) (row : Ω → O) (C : Channel O T U Y)

/-- The image of the retained experiment has the channel's joint law. -/
def Realizes : Prop :=
  ∀ Z : O → Y → ℝ, retained μ G (fun a => Z (row a) (τ a)) = C.mean (C.conditional Z)

namespace Realizes
variable {μ τ G row C} (h : Realizes μ τ G row C)
include h

theorem mean (f : Y → ℝ) :
    retained μ G (fun a => f (τ a)) = C.mean f := by
  refine (h (fun _ y => f y)).trans ?_
  apply sum_congr rfl
  intro y hy
  simp only [Channel.conditional, ← sum_mul, C.posterior_total hy, one_mul]

theorem fiber {y : Y} (hy : y ∈ C.live) (f : O → ℝ) :
    retained μ G (fun a => if τ a = y then f (row a) else 0) =
      C.records y * C.conditional (fun o _ => f o) y := by
  rw [h (fun o t => if t = y then f o else 0)]
  rw [Channel.mean, sum_eq_single_of_mem y hy]
  · simp [Channel.conditional]
  · intro z _ hz
    simp [Channel.conditional, hz]

theorem occurrence [Nonempty T] [Nonempty U] {y : Y} (hy : y ∈ C.live) :
    ∃ a, 0 < μ.p a ∧ G a ∧ τ a = y := by
  have hp : 0 < C.records y :=
    div_pos (mem_filter.mp hy).2 (mul_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := T)))
      (Nat.cast_pos.mpr (Fintype.card_pos (α := U))))
  have he := h.mean (fun z => if z = y then 1 else 0)
  simp only [Channel.mean, mul_ite, mul_one, mul_zero, sum_ite_eq', hy, ite_true] at he
  by_contra! hn
  have hz : avg μ (fun a => flag G a * (if τ a = y then 1 else 0)) = 0 := by
    apply sum_eq_zero
    intro a _
    rcases (μ.nonneg a).eq_or_lt with ha | ha
    · rw [← ha, zero_mul]
    by_cases hg : G a
    · simp [hn a ha hg]
    · simp [flag, hg]
  rw [retained, hz, zero_div] at he
  exact hp.ne he

omit h [Fintype O] [Fintype T] [Fintype U] [Fintype Y] in
theorem retained_fiber (μ : Law Ω) (τ : Ω → Y) (G E : Ω → Prop) {a : Ω}
    (ha : 0 < μ.p a) :
    retained μ G (fun x => if τ x = τ a then flag E x else 0) =
    prob (kernel μ τ a) (fun x => G x ∧ E x) * mass μ τ a / prob μ.p G := by
  change _ = posterior μ τ (flag (fun x => G x ∧ E x)) a * mass μ τ a / prob μ.p G
  rw [Resample.posterior_eq, div_mul_cancel₀ _ (mass_pos μ τ ha).ne', sum_filter, retained]
  apply congrArg (· / prob μ.p G)
  apply sum_congr rfl
  intro x _
  by_cases hg : G x <;> by_cases ht : τ x = τ a <;> simp [flag, hg, ht]

omit h [Fintype O] [Fintype T] [Fintype U] [Fintype Y] in
theorem post_pos (μ : Law Ω) (τ : Ω → Y) (G : Ω → Prop) {a : Ω}
    (ha : 0 < μ.p a) (hg : G a) : 0 < prob (kernel μ τ a) G := by
  refine sum_pos' (fun x _ => mul_nonneg (kernel_nonneg μ τ a x)
    (show 0 ≤ flag G x by unfold flag; split <;> simp)) ⟨a, mem_univ _, ?_⟩
  simp only [kernel, ite_true, flag, hg, mul_one]
  exact div_pos ha (mass_pos μ τ ha)

theorem conditional {a : Ω} (ha : 0 < μ.p a) (hg : G a) (hy : τ a ∈ C.live)
    (E : Ω → Prop) (f : O → ℝ) (he : ∀ x, 0 < μ.p x → G x → f (row x) = flag E x) :
    C.conditional (fun o _ => f o) (τ a) =
    prob (kernel μ τ a) (fun x => G x ∧ E x) / prob (kernel μ τ a) G := by
  have hl : C.records (τ a) =
      prob (kernel μ τ a) G * mass μ τ a / prob μ.p G := by
    have heq := h.mean (fun z => if z = τ a then 1 else 0)
    simp only [Channel.mean, mul_ite, mul_one, mul_zero, sum_ite_eq', hy, ite_true] at heq
    have he' := retained_fiber μ τ G (fun _ => True) ha
    simp only [show flag (fun _ : Ω => True) = fun _ => 1 by funext; simp [flag],
      and_true] at he'
    exact heq.symm.trans he'
  have hr : C.records (τ a) * C.conditional (fun o _ => f o) (τ a) =
      prob (kernel μ τ a) (fun x => G x ∧ E x) * mass μ τ a / prob μ.p G := by
    rw [← h.fiber hy f, ← retained_fiber μ τ G E ha]
    apply congrArg (· / prob μ.p G)
    apply sum_congr rfl
    intro x _
    rcases (μ.nonneg x).eq_or_lt with hx | hx
    · rw [← hx, zero_mul, zero_mul]
    by_cases hg' : G x
    · simp only [he x hx hg']
    · simp [flag, hg']
  have hz : 0 < prob μ.p G :=
    sum_pos' (fun x _ => mul_nonneg (μ.nonneg x)
      (show 0 ≤ flag G x by unfold flag; split <;> simp)) ⟨a, mem_univ _, by simpa [flag, hg]⟩
  have hp := post_pos μ τ G ha hg
  have hm := mass_pos μ τ ha
  rw [hl] at hr
  field_simp at hr ⊢
  linarith only [hr]

end Realizes

variable {ι κ γ β : Type*} [DecidableEq α] [Fintype κ] [DecidableEq κ]
  [Fintype γ] [DecidableEq γ] [Fintype β] [DecidableEq β] [DecidableEq ι]
  {F : Tables O α ι κ} {L : Side α ι κ γ} {R : Side α ι κ β} {N : ℕ}
  {D Λ : ℝ} {μ τ G row} (E : Probe F L R Y N D Λ)

/-- The probe uses the same hidden membership bits as the ordinary policy.
It may restrict to a smaller index set of representatives. -/
def SameBits (X : α → Ω → Bool) : Prop :=
  ∀ a, 0 < μ.p a → G a → ∀ i, Posterior.bit (F.X (row a)) i = flag (fun x => X i x) a

omit [DecidableEq κ] in
theorem probe_relative {X : α → Ω → Bool} {r η : ℝ} {W : Y → ℝ}
    (h : Realizes μ τ G row E.law)
    (he : SameBits (μ := μ) (G := G) (row := row) (F := F) X)
    (hc : Control μ τ G X r η W) :
    E.Relative (distance μ G X) W ∧ E.law.mean W ≤ 4 * √η + 4 * η + 10 * r := by
  have hbound (y : Y) (hy : y ∈ E.law.live) (i j : α) :
      |E.law.conditional (fun o _ => Pressure.disagreement (F.X o) i j) y -
        distance μ G X i j| ≤ W y * distance μ G X i j := by
    obtain ⟨a, ha, hg, rfl⟩ := h.occurrence hy
    have hh := h.conditional ha hg hy (fun x => X i x ≠ X j x)
      (fun o => Pressure.disagreement (F.X o) i j) (by
        intro x hx hg'
        rw [Pressure.disagreement, he x hx hg' i, he x hx hg' j]
        cases hi : X i x <;> cases hj : X j x <;> simp [flag, hi, hj])
    rw [hh, ← Movement.gap_eq]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      (hc.pair a (Realizes.post_pos μ τ G ha hg) i j)
  refine ⟨⟨fun y _ => hc.nonneg y, ?_, ?_⟩, (h.mean W).symm.trans_le hc.mean⟩
  · intro y hy i j
    have hh := (abs_le.mp (hbound y hy i j)).1
    unfold Channel.conditional at hh
    linarith only [hh]
  · intro y hy i j
    have hh := (abs_le.mp (hbound y hy i j)).2
    unfold Channel.conditional at hh
    linarith only [hh]

end
end SFM.RelativeGain
