module

public import SFM.FilterScales
public import SFM.InformationCost
public import SFM.RelativeGainJournal

/-!
# Refreshes of the stored oriented probabilities

The three watched probabilities are the two joint orientations and their
sum. A genuinely zero gap cannot cause a trigger, even if the truth of the
hidden flag changes between the two endpoints. Graph coverage, the live
floor and the stored erasures are required only at the beginning.
-/

@[expose] public section
namespace SFM.FilterTrigger
open Finset Movement Resample Information Ticks Budget InformationCost
open scoped Classical
noncomputable section

variable {Ω T Y : Type*} [Fintype Ω]

/-- The total disagreement is indexed by none. -/
def event (G : Ω → Prop) (x y : Ω → Bool) : Option Bool → Ω → Prop
  | none => fun a => G a ∧ x a ≠ y a
  | some o => oriented G x y o

omit [Fintype Ω] in
theorem event_iff (G : Ω → Prop) (x y : Ω → Bool) (o : Option Bool) (a : Ω) :
    event G x y o a ↔ G a ∧ x a ≠ y a ∧ ∀ t, o = some t → x a = t := by
  cases o with
  | none => simp [event]
  | some o => cases o <;> cases hx : x a <;> cases hy : y a <;>
      simp [event, oriented, hx, hy]

theorem event_le {p : Ω → ℝ} (hp : ∀ a, 0 ≤ p a)
    (G : Ω → Prop) (x y : Ω → Bool) (o : Option Bool) :
    prob p (event G x y o) ≤ gap G x y p := by
  rw [gap_eq]
  refine prob_mono hp fun a he => ?_
  exact ⟨((event_iff G x y o a).mp he).1, ((event_iff G x y o a).mp he).2.1⟩

omit [Fintype Ω] in
theorem event_nested {G G' : Ω → Prop} (hn : ∀ x, G' x → G x)
    (x y : Ω → Bool) (o : Option Bool) (a : Ω) :
    event G' x y o a → event G x y o a := by
  rw [event_iff, event_iff]
  exact fun h => ⟨hn a h.1, h.2⟩

omit [Fintype Ω] in
theorem event_lost {G G' : Ω → Prop}
    (x y : Ω → Bool) (o : Option Bool) (a : Ω) :
    event G x y o a → ¬event G' x y o a → G a ∧ ¬G' a := by
  rw [event_iff, event_iff]
  exact fun h h' => ⟨h.1, fun e => h' ⟨e, h.2⟩⟩

omit [Fintype Ω] in
theorem reads_total {p : Ω → ℝ} {r : Ω → Y} {G : Ω → Prop}
    {x y : Ω → Bool} (ho : ∀ o, Reads p r (oriented G x y o)) (o : Option Bool) :
    Reads p r (event G x y o) := by
  cases o with
  | some t => exact ho t
  | none =>
    have he (a) : event G x y none a ↔ oriented G x y false a ∨ oriented G x y true a := by
      cases hx : x a <;> cases hy : y a <;> simp [event, oriented, hx, hy]
    intro a b ha hb hab
    rw [he, he]
    exact or_congr (ho false a b ha hb hab) (ho true a b ha hb hab)

theorem zero_impossible (μ : Law Ω) (τ : Ω → T) {G G' : Ω → Prop}
    (hn : ∀ x, G' x → G x) (x y : Ω → Bool) (o : Option Bool) (a : Ω) {h : ℝ}
    (hm : h * gap G x y μ.p <
      |prob (kernel μ τ a) (event G' x y o) - prob μ.p (event G x y o)|) :
    0 < gap G x y μ.p := by
  by_contra! hz
  have he := le_antisymm ((event_le μ.nonneg G x y o).trans hz)
    (prob_nonneg μ.nonneg _)
  have hg := le_antisymm hz (gap_nonneg G x y μ.nonneg)
  have he' := le_antisymm ((prob_mono μ.nonneg (event_nested hn x y o)).trans he.le)
    (prob_nonneg μ.nonneg _)
  rw [prob_zero μ τ he' a, he, hg, mul_zero, sub_self, abs_zero] at hm
  exact lt_irrefl _ hm

theorem rejection_ge {n : ℕ} (s : Scale) (hsize : s.n = n) :
    1 / (n : ℝ)^3 ≤ s.p (-31360000) := by
  rw [← hsize, one_div, ← s.unit, pow_succ, sq, s.mul, s.mul, inv_le_iff_one_le_mul₀
    (s.positive _), s.mul]
  exact s.pzero.symm.le.trans (s.mono (by decide))

variable {L ι ε : Type*} [Fintype L] [DecidableEq L] {H : History Ω T}
    {X : L → Ω → Bool} {s : Scale} {n C N : ℕ}
    (J : ∀ l : Levels n, Journal H X N (unit l))

/-- These are exactly start-node checks. No regularity of the posterior
at the end of the watch is needed. -/
structure Live (s : Scale) (u : Stop H) (a : Ω) (G : Ω → Prop) : Prop where
  graph : RelativeGain.Registered unit J u a
  flags : RelativeGain.Erasures unit J u a (s.p (-31360000)) G
  kept : 1 - prob (kernel H.μ u.view a) G ≤ s.p (-31360000)
  floor : ∀ i j, 0 < gap G (X i) (X j) (kernel H.μ u.view a) →
    s.p (-32000064) ≤ gap G (X i) (X j) (kernel H.μ u.view a) /
      prob (kernel H.μ u.view a) G

theorem to_trigger (F : Bounds s L n C N) (u v : Stop H) {a : Ω}
    (ha : 0 < H.μ.p a) (hu : ∀ x, u.time x ≤ v.time x) (hv : v.time a ≤ N)
    {G G' : Ω → Prop} (hl : Live J s u a G) (hn : ∀ x, G' x → G x)
    (i j : L) (o : Option Bool)
    (hm : s.p (-960000) * gap G (X i) (X j) (kernel H.μ u.view a) <
      |prob (kernel H.μ v.view a) (event G' (X i) (X j) o) -
       prob (kernel H.μ u.view a) (event G (X i) (X j) o)|) :
    Nonempty (Trigger unit J u v a (fun x => G x ∧ ¬G' x)
      (s.p 672000) (jointFloor s) (s.p (-960000))) := by
  have hp : 0 < kernel H.μ u.view a a := by
    simp only [kernel, ite_true]
    exact div_pos ha (mass_pos H.μ u.view ha)
  have heq := kernel_at_start u v hu ha v.view (fun _ _ _ _ _ _ => Iff.rfl) hp
  have hpos : 0 < gap G (X i) (X j) (kernel H.μ u.view a) := by
    rw [← heq] at hm
    exact zero_impossible (startLaw u ha) v.view hn (X i) (X j) o a hm
  have hr := s.small (show (-31360000:ℤ) < 0 by decide)
  have hz : 1 / 2 ≤ prob (kernel H.μ u.view a) G := by linarith [hl.kept]
  have hg : jointFloor s ≤ gap G (X i) (X j) (kernel H.μ u.view a) := by
    have h₁ := (le_div_iff₀ (by linarith : 0 < prob (kernel H.μ u.view a) G)).mp
      (hl.floor i j hpos)
    unfold jointFloor
    linarith [mul_le_mul_of_nonneg_left hz (s.nn (-32000064))]
  have hC : 2 ≤ s.p 672000 := by
    have := s.step_le (show (0:ℤ) < 672000 by decide)
    rw [s.pzero] at this
    linarith
  obtain ⟨l, hc, hr'⟩ := RelativeGain.conditional_cover unit J unit_pos u ha
    ((hu a).trans hv) hl.graph (fun _ => round_up F.positive)
    (rejection_ge s F.actual) (by linarith) G hl.flags hl.kept hC (ratio_cost s)
    i j (fun _ => hg) hpos
  refine ⟨⟨_, _, l, _, hg, hc, ?_, event_le (kernel_nonneg _ _ _) G (X i) (X j) o,
    event_nested hn (X i) (X j) o, event_lost (X i) (X j) o, hm.le⟩⟩
  apply reads_total
  intro t x y hx hy hw
  apply hr' t x y hx hy
  rw [Journal.startRecords_at unit J unit_pos u l hx,
    Journal.startRecords_at unit J unit_pos u l hy]
  exact hw

variable [Fintype ι] [Fintype ε] (erase : ε → Ω → Option ℕ)

/-- The adaptive choices of pair and orientation are unrestricted. -/
theorem stored_refresh (F : Bounds s L n C N) (hj : Registered J erase s)
    (u v : ι → Stop H) (hv : Intervals N u v)
    (G G' Tg : ι → Ω → Prop) (hn : ∀ i x, G' i x → G i x)
    (hep : ∀ i a, 0 < H.μ.p a → G i a ∧ ¬ G' i a → ∃ e, during u v erase i e a)
    (ht : ∀ i a, 0 < H.μ.p a → Tg i a →
      Live J s (u i) a (G i) ∧ ∃ l r o,
      s.p (-960000) * gap (G i) (X l) (X r) (kernel H.μ (u i).view a) <
        |prob (kernel H.μ (v i).view a) (event (G' i) (X l) (X r) o) -
         prob (kernel H.μ (u i).view a) (event (G i) (X l) (X r) o)|)
    (hB : Journal.erasureMass H erase ≤ s.p 544000) :
    ∑ i, prob H.μ.p (Tg i) ≤ s.p 34592005 := by
  have hi := combined_le J erase F hj u v hv (s.positive (-960000))
  apply refresh_scaled s u v erase unit J unit_pos (s.positive (-960000)) F.n_pos
    hv.order hv.disjoint Tg (fun i a => G i a ∧ ¬ G' i a) hep _ hi hB
  intro i a ha hT
  obtain ⟨hl, l, r, o, hm⟩ := ht i a ha hT
  exact to_trigger J F (u i) (v i) ha (hv.order i) (hv.last i a) hl (hn i) l r o hm

end
end SFM.FilterTrigger
