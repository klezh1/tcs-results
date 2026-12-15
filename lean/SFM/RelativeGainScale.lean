module
public import SFM.RelativeGainPressure
public import SFM.InformationCostScales
public import SFM.InternalPriceBudget

/-!
# The conditional floor and the price of a probe

At a checked visit, each pair of distinct current representatives is
separated by at least 1/(nρ²) under the retained law. We derive both
ordinary and conditional coverage on every proposed experiment. A
k⁵ allowance already gives the mean bound needed in the cell tests.
-/

@[expose] public section
namespace SFM.RelativeGain
open Finset Resample Movement Ticks Information InternalPrice.Rates
open scoped Classical
noncomputable section

namespace Margin
variable (s : Budget.Scale)

theorem ordinary_factor : 2 ≤ s.p 1 := by
  have h := s.step_le (show (0 : ℤ) < 1 by decide)
  rw [s.pzero] at h
  linarith only [h]

theorem floor_order : 1 / s.n^3 ≤ s.p (-32000065) := by
  rw [div_le_iff₀ (pow_pos (zero_lt_one.trans_le s.one_le) _), ← power, s.mul]
  exact s.pzero.ge.trans (s.mono (by decide))

theorem ε_lower : 1 / s.n^3 ≤ ε s := (floor_order s).trans (s.mono (by decide : (-32000065 : ℤ) ≤ -31360000))

theorem ε_small : ε s ≤ 1 / 32 := s.small (show (-31360000 : ℤ) < 0 by decide)

theorem floor {g z : ℝ} (hz : 1 / 2 ≤ z) (h : 1 / (s.n * s.p 64) ≤ g / z) :
    s.p (-32000065) ≤ g := by
  have hz' : 0 < z := by linarith only [hz]
  have hq : 1 / (s.n * s.p 64) = s.p (-32000064) := by
    rw [div_eq_iff (mul_pos (zero_lt_one.trans_le s.one_le) (s.positive _)).ne',
      ← s.unit, s.mul, s.mul]
    exact s.pzero.symm
  rw [hq, le_div_iff₀ hz'] at h
  linarith only [h, mul_le_mul_of_nonneg_left hz (s.nn (-32000064)),
    s.step_le (show (-32000065 : ℤ) < -32000064 by decide), s.nn (-32000065)]

theorem probe_mean :
    4 * Real.sqrt (κ s * InternalPrice.Rates.gain s) + 4 * (κ s * InternalPrice.Rates.gain s) + 10 * ε s ≤ 1 / 16 :=
  (relative s).trans ((s.small (by decide)).trans (by norm_num))

end Margin

variable {Ω T L α V Y : Type*} [Fintype Ω] [Fintype L] [DecidableEq L]
  {H : History Ω T} {X : L → Ω → Bool} {N n : ℕ}
  (s : Budget.Scale) (J : ∀ l : InformationCost.Levels n, Journal H X N (InformationCost.unit l))
  (u : Stop H) (a : Ω) (G : Ω → Prop) (label : α → L)

/-- All hypotheses here concern the public visit and its fixed latent
events, before any outcome of the proposed experiment has been seen. -/
structure Launch : Prop where
  size : s.n = n
  time : u.time a ≤ N
  registered : Registered InformationCost.unit J u a
  flags : Erasures InformationCost.unit J u a (ε s) G
  limit : 1 - prob (kernel H.μ u.view a) G ≤ ε s
  distinct : ∀ i j, i ≠ j →
    1 / (s.n * s.p 64) ≤
      gap G (X (label i)) (X (label j)) (kernel H.μ u.view a) /
        prob (kernel H.μ u.view a) G

namespace Launch
variable {s J u a G label} (A : Launch s J u a G label)
include A

theorem half : 1 / 2 ≤ prob (kernel H.μ u.view a) G :=
  by linarith only [A.limit, Margin.ε_small s]

theorem scales (x : ℝ) (hx : 1 / s.n^3 ≤ x) (hx' : x ≤ 2) :
    ∃ l : InformationCost.Levels n, x ≤ InformationCost.unit l ∧
      InformationCost.unit l ≤ 2 * x := by
  have hn : 2 ≤ n := by
    have hh := (Margin.ordinary_factor s).trans (s.mono (show (1 : ℤ) ≤ 32000000 by decide))
    rw [s.unit, A.size] at hh
    exact_mod_cast hh
  rw [A.size] at hx
  exact InformationCost.round_up hn hx hx'

theorem lower (i j : α)
    (h : 0 < prob (kernel H.μ u.view a) (fun x => X (label i) x ≠ X (label j) x)) :
    s.p (-32000065) ≤ gap G (X (label i)) (X (label j)) (kernel H.μ u.view a) := by
  have hne : i ≠ j := by
    intro he
    simp [he, prob, flag] at h
  exact Margin.floor s A.half (A.distinct i j hne)

theorem ordinary (ha : 0 < H.μ.p a) (i j : α) :
    LocalCover (startLaw u ha)
      (Journal.startRecords InformationCost.unit J InformationCost.unit_pos u)
      (fun _ => True) (X (label i)) (X (label j)) (s.p 1) := by
  intro hp
  have hm : 0 < prob (kernel H.μ u.view a) (fun x => X (label i) x ≠ X (label j) x) := by
    simpa only [Movement.gap_eq, startLaw, true_and] using hp
  have hg := A.lower i j hm
  rw [Movement.gap_eq] at hg
  have hh := hg.trans (prob_mono (kernel_nonneg _ _ _) (fun _ h => h.2))
  exact ((ordinary_cover InformationCost.unit J InformationCost.unit_pos
    u ha A.time A.registered A.scales _ _ ((Margin.floor_order s).trans hh)).mono
      (Margin.ordinary_factor s)) hp

theorem conditional (ha : 0 < H.μ.p a) (i j : α) :
    LocalCover (startLaw u ha)
      (Journal.startRecords InformationCost.unit J InformationCost.unit_pos u)
      G (X (label i)) (X (label j)) (κ s) := by
  apply conditional_cover InformationCost.unit J InformationCost.unit_pos u ha A.time
    A.registered A.scales (Margin.ε_lower s) ((Margin.ε_small s).trans (by norm_num))
    G A.flags A.limit (two_le s) (floor_cost s)
  intro hp
  rw [Movement.gap_eq] at hp
  exact A.lower i j (hp.trans_le (prob_mono (kernel_nonneg _ _ _) (fun _ h => h.2)))

variable [Fintype V] {ν : Law V} {π : V → Ω}

theorem both (ha : 0 < H.μ.p a) (p : Projects (startLaw u ha) ν π) (i j : α) :
    let R := complete ν (pull π (Journal.startRecords InformationCost.unit J
      InformationCost.unit_pos u))
    Covered ν R (fun _ => True) (bits π X (label i)) (bits π X (label j)) (s.p 1) ∧
      Covered ν R (fun x => G (π x)) (bits π X (label i)) (bits π X (label j)) (κ s) :=
  ⟨p.covered (A.ordinary ha i j), p.covered (A.conditional ha i j)⟩

theorem test (ha : 0 < H.μ.p a) (p : Projects (startLaw u ha) ν π) (t : V → Y)
    {b : ℝ} (hb : 0 < b)
    (hB : decrease ν t (bits π X)
      (pull π (Journal.startRecords InformationCost.unit J InformationCost.unit_pos u))
      b s.n ≤ InternalPrice.Rates.gain s) :
    ∃ W, Control ν t (fun x => G (π x)) (fun i => bits π X (label i))
      (ε s) (κ s * InternalPrice.Rates.gain s) W :=
  p.quiet X _ b s.n t G hb (zero_lt_one.trans_le s.one_le) (s.nn _) A.half
    A.limit hB label (A.conditional ha)

end Launch
end
end SFM.RelativeGain
