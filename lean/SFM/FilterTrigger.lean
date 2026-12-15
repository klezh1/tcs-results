module

public import SFM.ExperimentBudget
public import SFM.Budget

/-!
# Probability triggers under a decreasing hidden event

At the start of a watch only the positive states of its own transcript
fiber need decode the event from the frozen journal. The new flag at the
end of the watch may differ. We charge a trigger either to the recorded
information or to the posterior mass erased in this interval.
-/

@[expose] public section
namespace SFM.FilterTrigger

open Finset Resample Movement Information Ticks
open scoped Classical

noncomputable section

variable {Ω T Y : Type*} [Fintype Ω]

/-- Equality on the actual support suffices to read an event. -/
def Reads (p : Ω → ℝ) (r : Ω → Y) (E : Ω → Prop) : Prop :=
  ∀ x y, 0 < p x → 0 < p y → r x = r y → (E x ↔ E y)

theorem Reads.decode {p : Ω → ℝ} {r : Ω → Y} {E : Ω → Prop}
    (he : Reads p r E) :
    ∃ s : Finset Y, ∀ x, 0 < p x → (E x ↔ r x ∈ s) := by
  refine ⟨(univ.filter (fun a => 0 < p a ∧ E a)).image r, fun x hx => ?_⟩
  constructor
  · intro h
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx, h⟩, rfl⟩
  · intro h
    obtain ⟨a, ha, har⟩ := mem_image.mp h
    obtain ⟨ha', hE⟩ := (mem_filter.mp ha).2
    exact (he a x ha' hx har).mp hE

theorem event_eq (p : Ω → ℝ) (r : Ω → Y) (E : Ω → Prop) (s : Finset Y)
    (hp : ∀ x, 0 ≤ p x) (he : ∀ x, 0 < p x → (E x ↔ r x ∈ s)) :
    ∑ y ∈ s, lawOf r p y = prob p E := by
  rw [law_event r p s (fun x => r x ∈ s) (fun _ => Iff.rfl)]
  unfold prob
  apply sum_congr rfl
  intro x _
  rcases (hp x).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  by_cases hh : E x
  · simp [flag, hh, (he x h).mp hh]
  · simp [flag, hh, mt (he x h).mpr hh]

theorem motion [Fintype Y] (μ : Law Ω) (τ : Ω → T) (a : Ω)
    {r : Ω → Y} {E : Ω → Prop} (he : Reads μ.p r E) {g I : ℝ}
    (hg : prob μ.p E ≤ g) (hc : cost μ τ r a ≤ g * I) :
    |prob (kernel μ τ a) E - prob μ.p E| ≤ g * rate I := by
  obtain ⟨s, hs⟩ := he.decode
  have hm : ∑ y ∈ s, lawOf r μ.p y = prob μ.p E := event_eq _ _ _ _ μ.nonneg hs
  have ht : ∑ y ∈ s, lawOf r (kernel μ τ a) y = prob (kernel μ τ a) E := by
    refine event_eq _ _ _ _ (kernel_nonneg μ τ a) fun x hx => hs x ?_
    exact lt_of_le_of_ne (μ.nonneg x) fun e => hx.ne' (by simp [kernel, ← e])
  rw [← ht, ← hm]
  exact event_bound _ _ (fun _ => prob_nonneg μ.nonneg _)
    (fun _ => prob_nonneg (kernel_nonneg μ τ a) _)
    (fun _ hz => prob_zero μ τ hz a) s (hm.trans_le hg) hc

/-- A relative change of size h requires information on the scale h². -/
theorem rate_lower {h I : ℝ} (hh : 0 ≤ h) (hsmall : h ≤ 1)
    (hi : 0 ≤ I) (hl : h ≤ rate I) : h ^ 2 ≤ 9 * I := by
  rcases le_total 1 I with hI | hI
  · nlinarith
  have hs : I ≤ Real.sqrt I := by
    nlinarith [Real.sq_sqrt hi, Real.sqrt_nonneg I]
  have h' : h ≤ 3 * Real.sqrt I := by unfold rate at hl; linarith
  nlinarith [Real.sq_sqrt hi]

theorem lowering {p : Ω → ℝ} (hp : ∀ a, 0 ≤ p a) {E F D : Ω → Prop}
    (hn : ∀ a, F a → E a) (hd : ∀ a, E a → ¬F a → D a) :
    |prob p F - prob p E| ≤ prob p D := by
  rw [abs_of_nonpos (sub_nonpos.mpr (prob_mono hp hn)), neg_sub]
  unfold prob
  rw [← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  by_cases h : E a
  · by_cases h' : F a
    · simpa only [flag, ite_eq_left h, ite_eq_left h', sub_self] using
        (mul_nonneg (hp a) (show 0 ≤ flag D a by unfold flag; split <;> simp))
    · simp only [flag, ite_eq_left h, ite_eq_right h', ite_eq_left (hd a h h'), mul_zero, sub_zero, le_refl]
  · have h' : ¬F a := fun x => h (hn _ x)
    simpa only [flag, ite_eq_right h, ite_eq_right h', sub_self] using
      (mul_nonneg (hp a) (show 0 ≤ flag D a by unfold flag; split <;> simp))

theorem fixed_trigger {h C g J : ℝ} (hh : 0 < h) (hsmall : h ≤ 1)
    (hC : 0 ≤ C) (hg : 0 < g) (hJ : 0 ≤ J)
    (hc : h * g ≤ g * rate (C * J)) :
    1 ≤ 9 * C / h ^ 2 * J := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hh 2), one_mul, mul_assoc]
  exact rate_lower hh.le hsmall (mul_nonneg hC hJ)
    (le_of_mul_le_mul_left (by rwa [mul_comm g h]) hg)

theorem changed_trigger {h C γ g J D : ℝ} (hh : 0 < h) (hsmall : h ≤ 1)
    (hC : 0 ≤ C) (hγ : 0 < γ) (hg : γ ≤ g) (hJ : 0 ≤ J) (hd : 0 ≤ D)
    (hc : h * g ≤ g * rate (C * J) + D) :
    1 ≤ 36 * C / h ^ 2 * J + 2 / (h * γ) * D := by
  rcases le_total (h * g) (2 * D) with h₁ | h₁
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hh hγ), one_mul]
    exact (mul_le_mul_of_nonneg_left hg hh.le).trans h₁
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [show 36 * C / h ^ 2 = 9 * C / (h / 2) ^ 2 by ring]
    exact fixed_trigger (by positivity) (by linarith) hC (hγ.trans_le hg) hJ (by linarith)


variable {L U ι ε : Type*} [Fintype L] [Fintype U] {H : History Ω T}
    {X : L → Ω → Bool} {N : ℕ} (d : U → ℝ) (J : ∀ l, Journal H X N (d l))

/-- The entropy and Huber comparison on a realized interval is the
pointwise charge of its end transcript at its own starting law. -/
theorem comparison_eq (hd : ∀ l, 0 < d l) (u v : Stop H)
    (hu : ∀ x, u.time x ≤ v.time x) {a : Ω} (ha : 0 < H.μ.p a) (b n : ℝ) :
    Journal.comparison d J b n u v a =
      charge (startLaw u ha) v.view X (Journal.startRecords d J hd u) b n a := by
  have hp : 0 < kernel H.μ u.view a a := by
    simp only [kernel, ite_true]
    exact div_pos ha (mass_pos H.μ u.view ha)
  have he := kernel_at_start u v hu ha v.view (fun _ _ _ _ _ _ => Iff.rfl) hp
  simp only [Journal.comparison, charge, spent, cost, he]
  rfl

theorem comparison_nonneg (hd : ∀ l, 0 < d l) (u v : Stop H)
    (hu : ∀ x, u.time x ≤ v.time x) {a : Ω} (ha : 0 < H.μ.p a)
    {b n : ℝ} (hb : 0 < b) (hn : 0 < n) :
    0 ≤ Journal.comparison d J b n u v a := by
  rw [comparison_eq d J hd u v hu ha]
  exact charge_nonneg _ _ _ _ hb hn _

/-- The scale and event can be chosen after the end transcript.
The recorded information in the right hand side is common to all. -/
theorem watch_motion (hd : ∀ l, 0 < d l) (u v : Stop H)
    (hu : ∀ x, u.time x ≤ v.time x) {a : Ω} (ha : 0 < H.μ.p a)
    {b n C g : ℝ} (hb : 0 < b) (hn : 0 < n)
    (l : U) (hl : d l ≤ g * C) {E : Ω → Prop}
    (he : Reads (kernel H.μ u.view a) ((J l).logbook (u.time a)) E)
    (hg : prob (kernel H.μ u.view a) E ≤ g) :
    |prob (kernel H.μ v.view a) E - prob (kernel H.μ u.view a) E| ≤
      g * rate (C * Journal.comparison d J b n u v a) := by
  let μ := startLaw u ha
  let R := Journal.startRecords d J hd u
  have hread : Reads μ.p (R.record l) E := by
    intro x y hx hy hr
    apply he x y hx hy
    exact (Journal.startRecords_at d J hd u l hx).symm.trans
      (hr.trans (Journal.startRecords_at d J hd u l hy))
  have hp : 0 < kernel H.μ u.view a a := by
    simp only [kernel, ite_true]
    exact div_pos ha (mass_pos H.μ u.view ha)
  have heq := kernel_at_start u v hu ha v.view (fun _ _ _ _ _ _ => Iff.rfl) hp
  have hj := comparison_nonneg d J hd u v hu ha hb hn
  have hpaid : spent μ v.view R a ≤ Journal.comparison d J b n u v a := by
    rw [comparison_eq d J hd u v hu ha]
    exact spent_le_charge _ _ _ _ hb hn _
  rw [← heq]
  refine motion μ v.view a hread hg ?_
  rw [← mul_assoc]
  exact (paid μ v.view R hpaid l).trans (mul_le_mul_of_nonneg_right hl hj)

/-- At a watch endpoint the tested event may have shrunk with the
hidden flag. The common deletion event need not be publicly visible. -/
structure Trigger (u v : Stop H) (a : Ω) (D : Ω → Prop) (C γ h : ℝ) where
  E : Ω → Prop
  F : Ω → Prop
  l : U
  g : ℝ
  floor : γ ≤ g
  price : d l ≤ g * C
  read : Reads (kernel H.μ u.view a) ((J l).logbook (u.time a)) E
  small : prob (kernel H.μ u.view a) E ≤ g
  nested : ∀ x, F x → E x
  erased : ∀ x, E x → ¬ F x → D x
  moved : h * g ≤ |prob (kernel H.μ v.view a) F - prob (kernel H.μ u.view a) E|

theorem watch_trigger (hd : ∀ l, 0 < d l) (u v : Stop H)
    (hu : ∀ x, u.time x ≤ v.time x) {a : Ω} (ha : 0 < H.μ.p a)
    {b n C γ h : ℝ} (hb : 0 < b) (hn : 0 < n) (hC : 0 ≤ C)
    (hγ : 0 < γ) (hh : 0 < h) (hs : h ≤ 1) {D : Ω → Prop}
    (q : Trigger d J u v a D C γ h) :
    1 ≤ 36 * C / h ^ 2 * Journal.comparison d J b n u v a +
      2 / (h * γ) * prob (kernel H.μ v.view a) D := by
  have hm := watch_motion d J hd u v hu ha hb hn q.l q.price q.read q.small
  have hl := lowering (kernel_nonneg H.μ v.view a) q.nested q.erased
  apply changed_trigger hh hs hC hγ q.floor (comparison_nonneg d J hd u v hu ha hb hn)
    (prob_nonneg (kernel_nonneg _ _ _) _)
  refine q.moved.trans ((abs_sub_le _ (prob (kernel H.μ v.view a) q.E) _).trans ?_)
  rw [add_comm]
  exact add_le_add hm hl

end
end SFM.FilterTrigger
