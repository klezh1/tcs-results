module

public import SFM.CenterUpdateRanges

/-!
# Direct and augmented distances on atoms

The transport cost is the shortcut through the dummy at the rounded
positions. A retained singleton may be arbitrarily close to a fixed bit
only before the conditional test. After the test the same positive floor
works on all distinct atom pairs and on all dummy edges.
-/

@[expose] public section
namespace SFM.CenterUpdate.Current.Active
open Finset Budget Layers SlabSlack
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type*} [Fintype V] [Fintype Ω] [Fintype κ] {s : Scale}
    {H : Current s V Ω σ κ} [Fintype α] [DecidableEq α] (P : H.Active α)

def metric (i j : P.Index) := H.M (P.mark i) (P.mark j)

def cost : Option P.Index → Option P.Index → ℝ
  | none,none => 0
  | some i,none => radius (P.angular i)
  | none,some j => radius (P.angular j)
  | some i,some j => H.G.capped H.q (P.mark i) (P.mark j)

theorem metric_pseudo : IsPseudometric P.metric where
  self _ := (H.G.pseudo H.q).self _
  symm _ _ := (H.G.pseudo H.q).symm _ _
  triangle _ _ _ := (H.G.pseudo H.q).triangle _ _ _

theorem representative (i : P.Index) : H.live (P.mark i) := P.live _

theorem distinct {i j : P.Index} (hne : i ≠ j) :
    H.now.raw (P.mark i) (P.mark j) ≠ 0 :=
  P.apart _ _ (fun h => hne (P.leader_injective h))

theorem min_cost (i j : P.Index) :
    P.cost (some i) (some j) =
      min (P.metric i j) (radius (P.angular i) + radius (P.angular j)) := rfl

theorem dominated (i j : P.Index) : P.cost (some i) (some j) ≤ P.metric i j :=
  min_le_left _ _

theorem radius_nonneg (i : P.Index) : 0 ≤ radius (P.angular i) :=
  CenterUpdate.radius_nonneg (H.q_range _)

theorem radius_guard (i j : P.Index) :
    radius (P.angular i) ≤ P.cost (some i) (some j) + radius (P.angular j) := by
  rw [P.min_cost,← min_add_add_right]
  exact le_min (H.G.radius_triangle H.q _ _) (by linarith only [P.radius_nonneg j])

theorem cost_pseudo : IsPseudometric P.cost where
  self := by
    rintro (_|i)
    · rfl
    · exact (H.G.capped_pseudo H.q_range).self _
  symm := by
    rintro (_|i) (_|j) <;> first | rfl | exact (H.G.capped_pseudo H.q_range).symm _ _
  triangle := by
    rintro (_|i) (_|j) (_|k)
    · simp [cost]
    · simp [cost]
    · change 0 ≤ radius (P.angular j) + radius (P.angular j)
      exact add_nonneg (P.radius_nonneg _) (P.radius_nonneg _)
    · rw [(show P.cost (some j) (some k) = P.cost (some k) (some j) from
        (H.G.capped_pseudo H.q_range).symm _ _),add_comm]
      exact P.radius_guard k j
    · simp [cost]
    · exact min_le_right _ _
    · exact P.radius_guard i j
    · exact (H.G.capped_pseudo H.q_range).triangle _ _ _

theorem metric_floor {i j : P.Index} (h : i ≠ j) :
    s.p (-32000320) ≤ P.metric i j := H.floor (P.distinct h)

theorem radius_floor (i : P.Index) : s.p (-32000320) ≤ radius (P.angular i) :=
  H.radius_floor (P.representative i)

theorem cost_floor (i j : Option P.Index) (h : i ≠ j) :
    s.p (-32000320) ≤ P.cost i j := by
  cases i <;> cases j
  · exact (h rfl).elim
  · exact P.radius_floor _
  · exact P.radius_floor _
  · rw [P.min_cost]
    exact le_min (P.metric_floor (mt (congrArg some) h))
      ((P.radius_floor _).trans (le_add_of_nonneg_right (P.radius_nonneg _)))

/-- The complete transport scale. A measurement scheme may also use a
smaller cost while retaining the full one for the transport reserve. -/
def scale : Slab.Scale P.Index where
  w := s.p (-31999680)
  g₀ := s.p (-32000704)
  κ := s.p (-1025)
  δ := s.p (-32000321)
  w_pos := s.positive _
  g₀_pos := s.positive _
  κ_pos := s.positive _
  δ_pos := s.positive _
  cost := P.cost
  nonneg := P.cost_pseudo.nonneg
  separated i j h := by
    linarith only [P.cost_floor i j h, s.nn (-32000321),
      s.step_le (show (-32000321 : ℤ) < -32000320 by decide)]

def residual (i : P.Index) := H.e (P.mark i)

theorem shift_eq : shift P.layout P.retained P.individual = P.residual := rfl

theorem move (i j : P.Index) :
    |P.residual i - P.residual j| ≤ s.p (-3) / 2 * P.metric i j := by
  by_cases h : i = j
  · subst j
    rw [sub_self,abs_zero,P.metric_pseudo.self,mul_zero]
  · exact H.direct (P.representative i) (P.representative j) (P.distinct h)

theorem dummy (i : P.Index) : |P.residual i| ≤ s.p (-3) / 2 * radius (P.angular i) :=
  H.end_bound (P.representative i)

theorem rounding (i j : P.Index) :
    |(P.value i - P.angular i) - (P.value j - P.angular j)| ≤ s.p (-3) / 2 * P.metric i j := by
  by_cases h : i = j
  · subst j
    rw [sub_self,abs_zero,P.metric_pseudo.self,mul_zero]
  · exact H.rounding_lip (P.distinct h)

theorem rounded (i : P.Index) :
    |P.angular i - P.value i| ≤ s.p (-3) / 2 * radius (P.angular i) := by
  refine (H.rounded (P.mark i)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (P.radius_floor i) (div_nonneg (s.nn _) (by norm_num))))
  rw [div_mul_eq_mul_div,s.mul]
  change s.p (-32000383) ≤ s.p (-32000323) / 2
  linarith only [s.step_le (show (-32000383 : ℤ) < -32000323 by decide),s.nn (-32000383)]

def remainder (i : P.Index) := P.angular i - P.value i - P.residual i

theorem remainder_bound (i : P.Index) :
    |P.remainder i| ≤ s.p (-3) * radius (P.angular i) :=
  (abs_sub _ _).trans (by linarith only [P.rounded i,P.dummy i])

theorem remainder_direct (i j : P.Index) :
    |P.remainder i - P.remainder j| ≤ s.p (-3) * P.metric i j := by
  have hh : |(P.angular i - P.value i) - (P.angular j - P.value j)| ≤
      s.p (-3) / 2 * P.metric i j := by
    rw [show P.angular i - P.value i - (P.angular j - P.value j) =
        -((P.value i - P.angular i) - (P.value j - P.angular j)) by ring,abs_neg]
    exact P.rounding i j
  rw [remainder,remainder,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith only [hh,P.move i j])

theorem transport (i j : Option P.Index) :
    |augment P.remainder i - augment P.remainder j| ≤ s.p (-3) * P.cost i j := by
  cases i <;> cases j
  · simp [augment,cost]
  · simpa only [augment,cost,zero_sub,abs_neg] using P.remainder_bound _
  · simpa only [augment,cost,sub_zero] using P.remainder_bound _
  · rename_i i j
    rw [P.min_cost,mul_min_of_nonneg _ _ (s.nn _)]
    exact le_min (P.remainder_direct i j) ((abs_sub _ _).trans
      (show |P.remainder i| + |P.remainder j| ≤ _ by
        linarith only [P.remainder_bound i,P.remainder_bound j]))

end
end SFM.CenterUpdate.Current.Active
