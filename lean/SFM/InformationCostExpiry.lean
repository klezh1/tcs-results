module

public import SFM.InformationCost
public import SFM.RelativeGainOrdinary

/-!
# Expirations initiated by a relative change of a distance

The bound uses the ordinary journals. Stripping the erasure slots leaves
the crossing graphs and all observations unchanged. Thus this count can
be made before bounding the expected total number of rejected epochs.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Budget Resample Movement Ticks Information
open scoped Classical
noncomputable section

variable {n C N : ℕ} {L Ω T ι : Type*} [Fintype L] [Fintype Ω]
    {H : History Ω T} {X : L → Ω → Bool} {s : Scale}

def ordinary {d : ℝ} (R : Journal H X N d) : Journal H X N d where
  edge := R.edge
  known := R.known
  rare := R.rare
  erased := fun _ _ => False
  separate := fun _ _ h => False.elim h

omit [Fintype L] in
theorem ordinary_edges {d : ℝ} (R : Journal H X N d) (a : Ω) (t : ℕ) :
    (ordinary R).edges a t = R.edges a t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Journal.edges, Journal.edges, ih]; rfl

theorem birth_floor (s : Scale) : 1 / s.n^3 ≤ 1 / (s.n * s.p 32) := by
  have hp := zero_lt_one.trans_le s.one_le
  have h : s.p 32 ≤ s.n^2 := by
    rw [sq, ← s.unit, s.mul]
    exact s.mono (by decide)
  apply one_div_le_one_div_of_le (mul_pos hp (s.positive 32))
  rw [pow_succ, mul_comm _ s.n]
  exact mul_le_mul_of_nonneg_left h hp.le

/-- A witness may be selected after the end of a watch. All pairs
spend the same scalar comparison at a given outcome. -/
def Moved (s : Scale) (X : L → Ω → Bool) (u v : Stop H) (a : Ω) : Prop :=
  ∃ i j, 1 / s.n^3 ≤ prob (kernel H.μ u.view a) (fun x => X i x ≠ X j x) ∧
    s.p (-4) * prob (kernel H.μ u.view a) (fun x => X i x ≠ X j x) ≤
    |prob (kernel H.μ v.view a) (fun x => X i x ≠ X j x) -
      prob (kernel H.μ u.view a) (fun x => X i x ≠ X j x)|

private theorem trigger_lower {g c : ℝ} (hg : 0 < g) (hc : 0 ≤ c)
    (h : s.p (-4) * g ≤ 2 * (g * rate (2 * c))) :
    (s.p (-4))^2 ≤ 72 * c := by
  have h₁ := s.positive (-4)
  have h₂ := s.small (show (-4:ℤ) < 0 by decide)
  have ht : s.p (-4) / 2 ≤ rate (2 * c) :=
    le_of_mul_le_mul_left (by linarith only [h]) hg
  have hk := FilterTrigger.rate_lower (by positivity) (by linarith) (by positivity) ht
  linarith only [hk]

private theorem trigger_sum {m : ℝ}
    (h : (s.p (-4))^2 * m ≤ 72 * (s.p 1 * s.p 32000000)) :
    m ≤ s.p 32000016 := by
  apply le_of_mul_le_mul_left _ (pow_pos (s.positive (-4)) 2)
  rw [sq, s.mul, s.mul] at h
  rw [sq, s.mul, s.mul]
  have h₀ := s.nn 32000001
  have h₁ := s.step_le (show (32000001 : ℤ) < 32000002 by decide)
  have h₂ := s.step_le (show (32000002 : ℤ) < 32000008 by decide)
  norm_num only at h ⊢
  linarith only [h, h₀, h₁, h₂]

variable [Fintype ι] [DecidableEq L] (J : ∀ l : Levels n, Journal H X N (unit l))

/-- Count all ordinary expirations without any assumption on the number
of epochs started. A padded or inactive interval need not have a complete
graph, since only a counted event uses the decoder. -/
theorem expirations_le (F : Bounds s L n C N)
    (graph : ∀ l a, 0 < H.μ.p a → Crossing.History univ ((J l).edges a N))
    (u v : ι → Stop H) (hv : Intervals N u v)
    (E : ι → Ω → Prop)
    (start : ∀ i a, 0 < H.μ.p a → E i a → RelativeGain.Registered unit J (u i) a)
    (change : ∀ i a, 0 < H.μ.p a → E i a → Moved s X (u i) (v i) a) :
    (∑ i, prob H.μ.p (E i)) ≤ s.p 32000016 := by
  let R := fun l => ordinary (J l)
  let erase := fun (_ : Unit) (_ : Ω) => (none : Option ℕ)
  have hr : Registered R erase s := by
    refine ⟨fun l a ha => ?_, fun _ _ _ _ h => False.elim h⟩
    rw [show R l = ordinary (J l) from rfl, ordinary_edges]
    exact (congrArg (fun i : DecidableEq L => @Crossing.History L i univ ((J l).edges a N))
      (Subsingleton.elim _ _)).mp (graph l a ha)
  have hm : Journal.erasureMass H erase = 0 := by
    simp [Journal.erasureMass, erase, prob, flag]
  have hb := s.positive (-960000)
  have hq := combined_le R erase F hr u v hv hb
  rw [hm, mul_zero, add_zero] at hq
  apply trigger_sum
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (by norm_num))
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  change s.p (-4)^2 * avg H.μ (flag (E i)) ≤ _
  rw [← avg_scale, ← avg_scale]
  refine avg_mono H.μ fun a ha => ?_
  have hc := FilterTrigger.comparison_nonneg unit R unit_pos (u i) (v i) (hv.order i) ha hb F.n_pos
  by_cases he : E i a
  · rw [flag, ite_eq_left he, mul_one]
    obtain ⟨k, j, hf, hw⟩ := change i a ha he
    have hs : RelativeGain.Registered unit R (u i) a := by
      intro l
      rw [show R l = ordinary (J l) from rfl, ordinary_edges]
      exact start i a ha he l
    have hd (x : ℝ) (hx : 1 / s.n^3 ≤ x) (hx' : x ≤ 2) :
        ∃ l : Levels n, x ≤ unit l ∧ unit l ≤ 2 * x := by
      rw [F.actual] at hx
      exact round_up F.positive hx hx'
    have hm' := RelativeGain.ordinary_motion unit R unit_pos hb F.n_pos (u i) (v i)
      (hv.order i) ha ((hv.order i a).trans (hv.last i a)) hs hd k j hf
    exact trigger_lower ((one_div_pos.mpr (pow_pos F.n_pos 3)).trans_le hf) hc (hw.trans hm')
  · rw [flag, ite_eq_right he, mul_zero]
    exact mul_nonneg (by norm_num) hc

end
end SFM.InformationCost
