module
public import SFM.MovementMetric
public import SFM.SlabSignals

/-!
# A fresh signal under the ordinary and retained laws

The public experiment is run under the ordinary posterior. The analysis of
its price sample uses the retained posterior. These two experiments need
not use the same indexing of their random seeds. The map below sends the
retained sample space to the ordinary one and compares only the recorded
partitions on positive paths.
-/

@[expose] public section
namespace SFM.PriceTransport

open Finset Movement Resample SlabSlack
open scoped Classical
noncomputable section

variable {Ω I U T : Type*} [Fintype U] {ν : SlabSlack.Law Ω}

/-- The image law is conditioning on the latent event. The recorded
observation need not identify the chosen sample or the retained flag. -/
structure Coupling (P : Signal ν I) (μ : Resample.Law U) (τ : U → T) (G : U → Prop) where
  map : P.State → U
  law : ∀ f, avg P.joint (fun a => f (map a)) = retained μ G f
  partition : ∀ a b, 0 < P.joint.p a → 0 < P.joint.p b →
    (P.observed a = P.observed b ↔ τ (map a) = τ (map b))

namespace Coupling

variable {P : Signal ν I} {μ : Resample.Law U} {τ : U → T} {G : U → Prop}
  (C : Coupling P μ τ G)

include C in
theorem retained_positive : 0 < prob μ.p G := by
  by_contra! h
  have h0 := le_antisymm h (prob_nonneg μ.nonneg G)
  have hx := C.law (fun _ => 1)
  rw [avg_const, retained, h0, div_zero] at hx
  exact one_ne_zero hx

private theorem holds {a : P.State} (ha : 0 < P.joint.p a) :
    0 < μ.p (C.map a) * flag G (C.map a) := by
  let f : U → ℝ := fun u => if C.map a = u then 1 else 0
  have h : 0 < avg P.joint (fun b => f (C.map b)) := by
    refine sum_pos' (fun b _ => mul_nonneg (P.joint.nonneg b) ?_) ⟨a, mem_univ a, ?_⟩
    · change 0 ≤ f (C.map b)
      unfold f
      split <;> simp
    · simpa [f] using ha
  rw [C.law, retained] at h
  have h' := (lt_div_iff₀ C.retained_positive).mp h
  simpa [avg, f] using h'

theorem positive {a : P.State} (ha : 0 < P.joint.p a) : 0 < μ.p (C.map a) := by
  have h := C.holds ha
  by_contra! hn
  rw [le_antisymm hn (μ.nonneg _), zero_mul] at h
  exact lt_irrefl _ h

theorem kept {a : P.State} (ha : 0 < P.joint.p a) : G (C.map a) := by
  by_contra h
  simpa [flag, h] using C.holds ha

theorem posterior_pos {a : P.State} (ha : 0 < P.joint.p a) :
    0 < prob (kernel μ τ (C.map a)) G := by
  refine sum_pos' (fun b _ => mul_nonneg (kernel_nonneg μ τ _ b) ?_) ⟨C.map a, mem_univ _, ?_⟩
  · unfold flag
    split <;> simp
  · simp only [kernel, ite_true, flag, C.kept ha, mul_one]
    exact div_pos (C.positive ha) (mass_pos μ τ (C.positive ha))

/-- The hidden table has its retained prior distribution even after we add
the randomness of an upcoming experiment. -/
theorem mean (F : Ω → ℝ) :
    ν.mean F = avg P.joint (fun a => F a.1) := by
  rw [avg, Fintype.sum_prod_type, SlabSlack.Law.mean, ← sum_coe_sort]
  refine sum_congr rfl (fun o _ => ?_)
  simp only [Signal.joint, ← sum_mul, ← mul_sum, P.total _ o.property, mul_one]

theorem mean_bit (X : U → Bool) (F : Ω → ℝ) (h : ∀ a, 0 < P.joint.p a →
    F a.1 = flag (fun u => X u = true) (C.map a)) :
    ν.mean F = center G X μ.p := by
  rw [mean (P := P)]
  have hpush : avg P.joint (fun a => F a.1) =
      avg P.joint (fun a => flag (fun u => X u = true) (C.map a)) := by
    refine sum_congr rfl fun a _ => ?_
    rcases (P.joint.nonneg a).eq_or_lt with ha | ha
    · simp [← ha]
    · exact congrArg (P.joint.p a * ·) (h a ha)
  rw [hpush, C.law, retained, center]
  apply congrArg (· / prob μ.p G)
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : G u <;> simp [flag, hu]

/-- The total retained probability of any event E in a reached transcript
fiber equals its *ordinary* conditional probability with the retention flag
included, times the ordinary fiber mass divided by the prior retained mass. -/
theorem fiber_event {a : P.State} (ha : 0 < P.joint.p a)
    (E : U → Prop) :
    (∑ b with P.observed b = P.observed a, P.joint.p b * flag E (C.map b)) =
      prob (kernel μ τ (C.map a)) (fun u => G u ∧ E u) *
        mass μ τ (C.map a) / prob μ.p G := by
  let f := fun u => if τ u = τ (C.map a) then flag E u else 0
  have he : (∑ b with P.observed b = P.observed a, P.joint.p b * flag E (C.map b)) =
      avg P.joint (fun b => f (C.map b)) := by
    rw [sum_filter]
    refine sum_congr rfl (fun b _ => ?_)
    rcases (P.joint.nonneg b).eq_or_lt with hb | hb
    · simp [← hb]
    · simp only [f, C.partition b a hb ha, mul_ite, mul_zero]
  rw [he, C.law, retained]
  change _ = posterior μ τ (flag (fun u => G u ∧ E u)) (C.map a) *
    mass μ τ (C.map a) / prob μ.p G
  rw [posterior_eq, div_mul_cancel₀ _ (mass_pos μ τ (C.positive ha)).ne', sum_filter]
  apply congrArg (· / prob μ.p G)
  refine sum_congr rfl fun u _ => ?_
  by_cases hg : G u <;> by_cases ht : τ u = τ (C.map a) <;> simp [f, flag, hg, ht]

theorem post_bit (X : U → Bool) (F : Ω → ℝ) (h : ∀ a, 0 < P.joint.p a →
    F a.1 = flag (fun u => X u = true) (C.map a))
    {a : P.State} (ha : 0 < P.joint.p a) :
    posterior P.joint P.observed (fun b => F b.1) a =
      center G X (kernel μ τ (C.map a)) := by
  have hm := C.fiber_event ha (fun _ => True)
  simp only [flag, ite_true, mul_one, and_true] at hm
  have hm' : mass P.joint P.observed a =
      prob (kernel μ τ (C.map a)) G * mass μ τ (C.map a) / prob μ.p G := by
    refine Eq.trans ?_ hm
    unfold mass
    apply sum_congr _ (fun _ _ => rfl)
    ext b
    simp
  have he : (∑ b with P.observed b = P.observed a, P.joint.p b * F b.1) =
      ∑ b with P.observed b = P.observed a, P.joint.p b * flag (fun u => X u = true) (C.map b) := by
    refine sum_congr rfl fun b _ => ?_
    rcases (P.joint.nonneg b).eq_or_lt with hb | hb
    · simp [← hb]
    · rw [h b hb]
  rw [posterior_eq, hm']
  have he' := he.trans (C.fiber_event ha (fun u => X u = true))
  refine Eq.trans (congrArg (· / _) (Eq.trans ?_ he')) ?_
  · apply sum_congr _ (fun _ _ => rfl)
    ext b
    simp
  · rw [center, ones, div_div_div_cancel_right₀ C.retained_positive.ne',
      mul_div_mul_right _ _ (mass_pos μ τ (C.positive ha)).ne']

end Coupling
end
end SFM.PriceTransport
