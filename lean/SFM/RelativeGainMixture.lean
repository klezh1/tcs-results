module
public import SFM.RelativeGainProjection
public import SFM.RelativeGainRefinement

/-!
# A test with an independent public setting

The laws conditional on each setting can still include private, input-
dependent signal outcomes. The launch posterior is the same in every
setting. Revealing the setting averages the ordinary gains exactly.
-/

@[expose] public section
namespace SFM.RelativeGain
open Finset Resample Movement
open scoped Classical
noncomputable section

variable {Ω V S Y L U : Type*} {Z : U → Type*}
  [Fintype Ω] [Fintype V] [Fintype S]

/-- First draw i from p and then a conditional state from q i. -/
def combine (p : Law S) (q : S → Law V) : Law (S × V) where
  p x := p.p x.1 * (q x.1).p x.2
  nonneg x := mul_nonneg (p.nonneg _) ((q x.1).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, Law.total, mul_one]

theorem combine_mean (p : Law S) (q : S → Law V) (f : S × V → ℝ) :
    avg (combine p q) f = avg p (fun i => avg (q i) (fun x => f (i,x))) := by
  simp only [avg, Fintype.sum_prod_type, combine, mul_assoc, mul_sum]

theorem combine_fst (p : Law S) (q : S → Law V) : Projects p (combine p q) Prod.fst := by
  intro f
  rw [combine_mean]
  simp only [avg_const]

variable (μ : Law Ω) (p : Law S) (q : S → Law V) (π : V → Ω)
    (h : ∀ i, Projects μ (q i) π) (t : S → V → Y)

include h in
theorem combine_projects : Projects μ (combine p q) (fun a => π a.2) := by
  intro f
  rw [combine_mean]
  have he (i : S) := h i f
  simp only [he, avg_const]

/-- In the comparison with separate settings both the setting and the
observation under that setting are recorded. -/
def disclose (a : S × V) : S × Y := (a.1, t a.1 a.2)

private def portion {A D : Type*} [Fintype A] (p : Law A) (u : A → D) (a : A) (f : A → ℝ) :=
  ∑ x with u x = u a, p.p x * f x

private theorem combine_fiber (i : S) (a : V) (g : V → ℝ) :
    portion (combine p q) (disclose t) (i,a) (fun x => g x.2) =
      p.p i * portion (q i) (t i) a g := by
  unfold portion
  rw [sum_filter, Fintype.sum_prod_type, sum_eq_single_of_mem i (mem_univ i)]
  · simp only [disclose, Prod.mk.injEq, true_and, combine, sum_filter, mul_sum,
      mul_ite, mul_zero, mul_assoc]
  · intro j _ hji
    simp [disclose, hji]

theorem combine_post (i : S) (hi : 0 < p.p i) (a : V) (g : V → ℝ) :
    posterior (combine p q) (disclose t) (fun x => g x.2) (i,a) = posterior (q i) (t i) g a := by
  have hm : mass (combine p q) (disclose t) (i,a) = p.p i * mass (q i) (t i) a := by
    simpa only [mass, portion, mul_one] using combine_fiber p q t i a (fun _ => 1)
  have hf := combine_fiber p q t i a g
  unfold portion at hf
  rw [posterior_eq, posterior_eq, hf, hm, mul_div_mul_left _ _ hi.ne']

variable [Fintype U] [∀ l, Fintype (Z l)] [Fintype L] (X : L → Ω → Bool)
  (R : Records Ω U Z) (b n : ℝ)

omit [Fintype Ω] in
theorem combine_energy (i : S) (hi : 0 < p.p i) (a : V) (ha : 0 < (q i).p a) :
    energy (bits (fun x : S × V => π x.2) X) (pull (fun x : S × V => π x.2) R) b n
      (kernel (combine p q) (disclose t) (i,a)) =
    energy (bits π X) (pull π R) b n (kernel (q i) (t i) a) := by
  have hp : 0 < (combine p q).p (i,a) := mul_pos hi ha
  let c : Law (S × V) :=
    ⟨kernel (combine p q) (disclose t) (i,a), kernel_nonneg _ _ _, kernel_total _ _ hp⟩
  let d : Law V := ⟨kernel (q i) (t i) a, kernel_nonneg _ _ _, kernel_total _ _ ha⟩
  have hc : Projects d c Prod.snd := combine_post p q t i hi a
  exact hc.energy_eq (bits π X) (pull π R) b n

include h in
theorem combine_decrease :
    decrease (combine p q) (disclose t) (bits (fun x => π x.2) X) (pull (fun x => π x.2) R) b n =
      avg p (fun i => decrease (q i) (t i) (bits π X) (pull π R) b n) := by
  have hc := combine_projects μ p q π h
  have he := fun i => (h i).energy_eq X R b n
  simp only [decrease, hc.energy_eq, he, avg_sub, avg_const]
  rw [combine_mean]
  refine congrArg (energy X R b n μ.p - ·) ?_
  apply sum_congr rfl
  intro i _
  rcases (p.nonneg i).eq_or_lt with hi | hi
  · rw [← hi, zero_mul, zero_mul]
  apply congrArg (p.p i * ·)
  apply sum_congr rfl
  intro a _
  rcases ((q i).nonneg a).eq_or_lt with ha | ha
  · rw [← ha, zero_mul, zero_mul]
  exact congrArg ((q i).p a * ·) (combine_energy p q π t X R b n i hi a ha)

include h in
/-- The posterior cost of this observation alone is bounded by the
average over the independently chosen settings. -/
theorem combine_bound {B : ℝ} (hb : 0 < b) (hn : 0 < n)
    (hm : ∀ i, decrease (q i) (t i) (bits π X) (pull π R) b n ≤ B) :
    decrease (combine p q) (fun a => t a.1 a.2) (bits (fun x => π x.2) X)
      (pull (fun x => π x.2) R) b n ≤ B := by
  refine (decrease_le (combine p q) _ (disclose t)
    (fun _ _ e => congrArg Prod.snd e) _ _ hb hn).trans ?_
  rw [combine_decrease μ p q π h t X R b n]
  exact (avg_mono _ (g := fun _ => B) (fun i _ => hm i)).trans_eq (avg_const _ _)

end
end SFM.RelativeGain
