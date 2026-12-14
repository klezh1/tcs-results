module

public import SFM.EpochCover

/-!
# An epoch's total rejection probability

The ordinary birth distribution includes all future randomness. The
events in the argument refer to that one distribution. The cover may
grow after a rejection, and the additional registrations may in turn
cause rejections. No fixed bound on the number of visits is used beyond
finiteness of the slot sets.
-/

@[expose] public section
namespace SFM.Epoch
open Finset Resample Movement
open scoped Classical
noncomputable section

variable {Ω ι J K L T : Type*} [Fintype Ω] (μ : Law Ω)

theorem sum_avg (S : Finset J) (f : J → Ω → ℝ) :
    avg μ (fun a => ∑ j ∈ S, f j a) = ∑ j ∈ S, avg μ (f j) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem split_event (E F G : Ω → Prop) (h : ∀ a, E a → F a ∨ G a) :
    prob μ.p E ≤ prob μ.p F + prob μ.p G := by
  change avg μ (flag E) ≤ avg μ (flag F) + avg μ (flag G)
  rw [← avg_add]
  apply avg_mono
  intro a _
  by_cases he : E a <;> by_cases hf : F a <;> by_cases hg : G a <;>
    first | solve | simp [flag, he, hf, hg] | exact ((h a he).elim hf hg).elim

/-- Public slots at one scale of the birth distances. The hard
matching bound concerns the entire realized list at that scale. -/
structure Band (ι T : Type*) [Fintype ι] (C : ℝ) (lost : Ω → Prop) where
  choices : Selections Ω ι T
  split : ι → Ω → Prop
  keep : ι → Ω → Prop
  d : ι → ℝ
  v : ℝ
  pos : 0 < v
  band : ∀ i, v / 2 ≤ d i
  hard : ∀ a, 0 < μ.p a → ∑ i, flag (choices.hit split i) a ≤ C * v
  removed : ∀ i a, choices.active i a → ¬keep i a → lost a
  trigger : ∀ i a, 0 < μ.p a → choices.active i a →
    9 / 10 * d i ≤ prob (kernel μ (choices.view i) a) (split i) ∧
    prob (kernel μ (choices.view i) a) (fun b => split i b ∧ keep i b) ≤ d i / 2

variable [Fintype ι] [Fintype L]

/-- A fresh uncovered exception contributes two endpoints. -/
theorem cover_size (A : Ω → ℝ) {C : ℝ} {lost : Ω → Prop}
    (B : L → Band μ ι T C lost)
    (hp : ∀ a, 0 < μ.p a → A a ≤ 2 * ∑ l, (B l).choices.tally a) :
    avg μ A ≤ (10 * Fintype.card L * C) * prob μ.p lost := by
  refine (avg_mono μ hp).trans ?_
  rw [avg_scale, sum_avg μ univ (fun l => (B l).choices.tally)]
  calc
    _ ≤ 2 * ∑ _ : L, 5 * C * prob μ.p lost := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num)
      intro l _
      let q := B l
      exact q.choices.exceptional μ q.split q.keep lost q.d q.pos q.band
        q.hard q.removed q.trigger
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- The list of all registrations includes the inside graph and the
crossing insertions. D bounds the number of inside registrations per
exceptional vertex. The death slots correspond to crossing retirements
at distance greater than 4u, excluding retirements by new endpoints. -/
structure Register (J K T : Type*) [Fintype J] [Fintype K] (A : Ω → ℝ)
    (D cutoff : ℝ) where
  add : Selections Ω J T
  retire : Selections Ω J T
  early : J → Ω → Prop
  late : J → Ω → Prop
  graph : Selections Ω K T
  bad : K → Ω → Prop
  u : ℝ
  pos : 0 < u
  nested : ∀ i a, retire.active i a → late i a → add.active i a ∧ early i a
  cheap : ∀ i a, 0 < μ.p a → add.active i a → prob (kernel μ (add.view i) a) (early i) ≤ u
  expensive : ∀ i a, 0 < μ.p a → retire.active i a →
    4 * u ≤ prob (kernel μ (retire.view i) a) (late i)
  accounting : ∀ a, 0 < μ.p a → add.tally a ≤ retire.tally a + 2 * A a
  sparse : ∀ a, 0 < μ.p a → graph.tally a ≤ D * A a + add.tally a
  price : ∀ i a, 0 < μ.p a → graph.active i a →
    prob (kernel μ (graph.view i) a) (bad i) ≤ 5 * u
  stop : Ω → Prop
  excess : ∀ a, 0 < μ.p a → stop a →
    cutoff * u ≤ ∑ i, flag (graph.hit bad i) a

variable [Fintype J] [Fintype K]

theorem register_bound {A : Ω → ℝ} {D cutoff : ℝ}
    (q : Register μ J K T A D cutoff) (hc : 0 < cutoff) :
    prob μ.p q.stop ≤ (5 * (D + 3) / cutoff) * avg μ A := by
  have hr := q.add.retirement μ q.retire q.early q.late q.pos q.nested q.cheap q.expensive
  have hi := q.add.insertions μ q.retire A hr q.accounting
  have hs := avg_mono μ q.sparse
  rw [avg_add, avg_scale] at hs
  have he : q.graph.count μ ≤ (D + 3) * avg μ A := by
    unfold Selections.count at hi ⊢
    linarith
  have h₁ : cutoff * q.u * prob μ.p q.stop ≤ q.graph.risk μ q.bad := by
    change cutoff * q.u * avg μ (flag q.stop) ≤ _
    rw [← avg_scale, Selections.risk_eq]
    apply avg_mono
    intro a ha
    by_cases h : q.stop a
    · rw [flag, ite_eq_left h, mul_one]
      exact q.excess a ha h
    · rw [flag, ite_eq_right h, mul_zero]
      exact sum_nonneg fun _ _ => by unfold flag; split <;> simp
  have h₂ := q.graph.upper μ q.bad q.price
  have hu := q.pos
  have h₃ := mul_le_mul_of_nonneg_left he (show 0 ≤ 5 * q.u by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  apply le_of_mul_le_mul_left _ hu
  linarith

/-- The event of further removal is covered by the mergers' deleted
disagreements. At most twice the final cover size many mergers occur. -/
theorem merge_bound (A : Ω → ℝ) (M : Selections Ω J T) (E : J → Ω → Prop)
    {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ a, 0 < μ.p a → M.tally a ≤ 2 * A a)
    (he : ∀ i a, 0 < μ.p a → M.active i a → prob (kernel μ (M.view i) a) (E i) ≤ r) :
    prob μ.p (fun a => ∃ i ∈ univ, M.hit E i a) ≤ (2 * r) * avg μ A := by
  have h := avg_mono μ hc
  rw [avg_scale] at h
  refine (Exclusion.union_le μ univ (M.hit E)).trans ((M.upper μ E he).trans ?_)
  rw [mul_comm 2 r, mul_assoc]
  exact mul_le_mul_of_nonneg_left h hr

/-- The cutoff and floor can be chosen so that their combined feedback
is at most half the terminal rejection probability. This comparison
uses the probability at epoch birth, including the final failed visit. -/
theorem epoch_bound {C D r cutoff : ℝ} {lost initial : Ω → Prop}
    (A : Ω → ℝ) (B : L → Band μ ι T C lost)
    (M : Selections Ω J T) (E : J → Ω → Prop)
    (R : L → Register μ J K T A D cutoff)
    (hp : ∀ a, 0 < μ.p a → A a ≤ 2 * ∑ l, (B l).choices.tally a)
    (hc : ∀ a, 0 < μ.p a → M.tally a ≤ 2 * A a)
    (he : ∀ i a, 0 < μ.p a → M.active i a → prob (kernel μ (M.view i) a) (E i) ≤ r)
    (hall : ∀ a, lost a → initial a ∨ (∃ i ∈ univ, M.hit E i a) ∨ ∃ l ∈ univ, (R l).stop a)
    (hr : 0 ≤ r) (hd : 0 ≤ D) (ht : 0 < cutoff)
    (hsmall : (2 * r + Fintype.card L * (5 * (D + 3) / cutoff)) *
      (10 * Fintype.card L * C) ≤ 1 / 2) :
    prob μ.p lost ≤ 2 * prob μ.p initial := by
  let m := fun a => ∃ i ∈ univ, M.hit E i a
  let f := fun a => ∃ l ∈ univ, (R l).stop a
  have hl := split_event μ lost initial (fun a => m a ∨ f a) hall
  have hm := split_event μ (fun a => m a ∨ f a) m f (fun _ h => h)
  have h₁ : prob μ.p m ≤ (2 * r) * avg μ A := merge_bound μ A M E hr hc he
  have h₂ : prob μ.p f ≤ Fintype.card L * (5 * (D + 3) / cutoff) * avg μ A := by
    refine (Exclusion.union_le μ univ (fun l => (R l).stop)).trans ?_
    calc
      _ ≤ ∑ _ : L, 5 * (D + 3) / cutoff * avg μ A :=
        sum_le_sum fun l _ => register_bound μ (R l) ht
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
  have h₃ := mul_le_mul_of_nonneg_left (cover_size μ A B hp)
    (show 0 ≤ 2 * r + Fintype.card L * (5 * (D + 3) / cutoff) by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hsmall (prob_nonneg μ.nonneg lost)
  linarith

end
end SFM.Epoch
