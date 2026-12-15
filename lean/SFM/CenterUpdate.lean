module

public import SFM.CenterUpdateGeometry
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Simultaneous choice of the individual positions

Take the minimum of the upper cones, including the cone from the dummy.
A path from a label through the dummy cannot improve on that cone, so it
suffices to use uncapped edges to the other labels. The contraction is
global on the real function space. The trial box is preserved at every
iterate and hence at the fixed point.
-/

@[expose] public section
namespace SFM.CenterUpdate

open Finset
open scoped NNReal Classical

noncomputable section

variable {α ι : Type*}

def clip (v : ℝ) := max 0 (min 1 v)

theorem clip_range (v : ℝ) : 0 ≤ clip v ∧ clip v ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clip_eq {v : ℝ} (hv : 0 ≤ v ∧ v ≤ 1) : clip v = v := by
  rw [clip, min_eq_right hv.2, max_eq_right hv.1]

theorem clip_lip (u v : ℝ) : |clip u - clip v| ≤ |u - v| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ le_rfl)))
  all_goals simp [abs_nonneg]

/-- Birth, ordinary and retained means at one reset, together with the
labels allowed to move and the current upper bound on rejection. -/
structure Snapshot (α : Type*) where
  birth : α → ℝ
  ordinary : α → ℝ
  retained : α → ℝ
  marked : Finset α
  R : ℝ
  R_nn : 0 ≤ R
  birth_range : ∀ i, 0 ≤ birth i ∧ birth i ≤ 1
  retained_range : ∀ i, 0 ≤ retained i ∧ retained i ≤ 1
  changed : ∀ i, |retained i - ordinary i| ≤ R

namespace Snapshot

variable (P : Snapshot α)

def drift (i : α) := P.ordinary i - P.birth i

def lo (i : α) :=
  if i ∈ P.marked then P.drift i - 2 * P.R else P.retained i - P.birth i

def hi (i : α) :=
  if i ∈ P.marked then P.drift i + 2 * P.R else P.retained i - P.birth i

structure Trial (x : α → ℝ) : Prop where
  range : ∀ i, 0 ≤ x i ∧ x i ≤ 1
  nearby : ∀ i, |x i - P.birth i| ≤ 3 * P.R
  fixed : ∀ i ∉ P.marked, x i = P.birth i

theorem initial : P.Trial P.birth :=
  ⟨P.birth_range, fun _ => by simp [P.R_nn], fun _ _ => rfl⟩

variable [Fintype ι] (G : Geometry α ι) (ε : ℝ)

/-- The interval inequalities with one or two ordinary vertices.
The left and right inequalities are the comparisons to the dummy. -/
structure Compatible (x : α → ℝ) : Prop where
  left : ∀ i, P.lo i ≤ ε * radius (x i)
  right : ∀ i, -(ε * radius (x i)) ≤ P.hi i
  pair : ∀ i j, P.lo i - P.hi j ≤ ε * G.metric x i j

/-- The residual satisfies the full capped metric inequality. -/
structure Correct (x : α → ℝ) : Prop extends P.Trial x where
  endpoint : ∀ i, |P.retained i - x i| ≤ ε * radius (x i)
  pair : ∀ i j, |(P.retained i - x i) - (P.retained j - x j)| ≤ ε * G.capped x i j

variable [Fintype α] [Nonempty α]

def cone (x : α → ℝ) (i j : α) := P.hi j + ε * G.metric x i j

def value (x : α → ℝ) (i : α) :=
  min (ε * radius (x i)) (univ.inf' univ_nonempty (P.cone G ε x i))

def step (x : α → ℝ) (i : α) := clip (P.retained i - P.value G ε x i)

theorem value_le (x : α → ℝ) (i j : α) :
    P.value G ε x i ≤ P.hi j + ε * G.metric x i j :=
  (min_le_right _ _).trans (inf'_le (P.cone G ε x i) (mem_univ j))

theorem value_mem {x : α → ℝ} (h : P.Compatible G ε x) (i : α) :
    P.lo i ≤ P.value G ε x i ∧ P.value G ε x i ≤ P.hi i := by
  refine ⟨le_min (h.left i) (le_inf' _ _ ?_), ?_⟩
  · intro j _
    unfold cone
    linarith only [h.pair i j]
  · simpa only [(G.pseudo x).self, mul_zero, add_zero] using P.value_le G ε x i i

theorem value_radius {x : α → ℝ} (he : 0 ≤ ε) (hx : P.Trial x)
    (h : P.Compatible G ε x) (i : α) : |P.value G ε x i| ≤ ε * radius (x i) := by
  apply abs_le.mpr
  refine ⟨le_min ?_ (le_inf' _ _ ?_), min_le_left _ _⟩
  · exact neg_le_self (mul_nonneg he (radius_nonneg (hx.range i)))
  · intro j _
    have h₁ := mul_le_mul_of_nonneg_left (G.radius_triangle x j i) he
    rw [(G.pseudo x).symm j i, mul_add] at h₁
    unfold cone
    linarith only [h.right j, h₁]

theorem value_diff (he : 0 ≤ ε) (x : α → ℝ) (i j : α) :
    P.value G ε x i - P.value G ε x j ≤ ε * G.metric x i j := by
  have hd := G.pseudo x
  rcases min_choice (ε * radius (x j)) (univ.inf' univ_nonempty (P.cone G ε x j))
      with h | h
  · have h₁ := mul_le_mul_of_nonneg_left (G.radius_triangle x i j) he
    have h₂ : P.value G ε x i ≤ ε * radius (x i) := min_le_left _ _
    rw [show P.value G ε x j = _ from h]
    linarith only [h₁, h₂]
  · obtain ⟨u, _, h₁⟩ := exists_mem_eq_inf' univ_nonempty (P.cone G ε x j)
    rw [show P.value G ε x j = _ from h.trans h₁, cone]
    linarith only [P.value_le G ε x i u, mul_le_mul_of_nonneg_left (hd.triangle i j u) he]

theorem value_pair {x : α → ℝ} (he : 0 ≤ ε) (hx : P.Trial x)
    (h : P.Compatible G ε x) (i j : α) :
    |P.value G ε x i - P.value G ε x j| ≤ ε * G.capped x i j := by
  have hd := P.value_diff G ε he x j i
  rw [(G.pseudo x).symm j i] at hd
  unfold Geometry.capped shortcut
  rcases min_choice (G.metric x i j) (radius (x i) + radius (x j)) with hh | hh <;> rw [hh]
  · exact abs_sub_le_iff.mpr ⟨P.value_diff G ε he x i j, hd⟩
  · rw [mul_add]
    exact (abs_sub _ _).trans (add_le_add (P.value_radius G ε he hx h i)
      (P.value_radius G ε he hx h j))

theorem step_trial {x : α → ℝ} (h : P.Compatible G ε x) : P.Trial (P.step G ε x) := by
  have fixed (i : α) (hi : i ∉ P.marked) : P.step G ε x i = P.birth i := by
    obtain ⟨h₁, h₂⟩ := P.value_mem G ε h i
    simp only [lo, hi, ite_false, Snapshot.hi] at h₁ h₂
    rw [step, le_antisymm h₂ h₁, sub_sub_cancel, clip_eq (P.birth_range i)]
  refine ⟨fun _ => clip_range _, ?_, fixed⟩
  intro i
  by_cases hi : i ∈ P.marked
  · have h₁ := P.value_mem G ε h i
    simp only [lo, Snapshot.hi, hi, ite_true, drift] at h₁
    rw [step, ← clip_eq (P.birth_range i)]
    refine (clip_lip _ _).trans ?_
    exact abs_sub_le_iff.mpr ⟨by linarith only [(abs_sub_le_iff.mp (P.changed i)).1, h₁.1],
      by linarith only [(abs_sub_le_iff.mp (P.changed i)).2, h₁.2]⟩
  · rw [fixed i hi]
    simp [P.R_nn]

/-- Dependence on the trial vector uses the original exterior sets.
The signed residual at every vertex changes by at most ε/4 in sup norm. -/
theorem value_lip {x y : α → ℝ} (he : 0 ≤ ε) {t : ℝ} (h : ∀ i, |x i - y i| ≤ t)
    (i : α) : |P.value G ε x i - P.value G ε y i| ≤ ε * (t / 4) := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [← mul_sub, abs_mul, abs_of_nonneg he]
    apply mul_le_mul_of_nonneg_left _ he
    exact (radius_lip _ _).trans (by linarith only [h i, abs_nonneg (x i - y i)])
  · refine abs_inf_sub_inf _ _ _ fun j _ => ?_
    unfold cone
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_left (G.metric_lip h i j) he

theorem contracts (he : 0 ≤ ε) (he' : ε < 4) :
    ContractingWith (⟨ε / 4, by positivity⟩ : ℝ≥0) (P.step G ε) := by
  constructor
  · change ε / 4 < 1
    linarith only [he']
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change _ ≤ (ε / 4) * dist x y
    refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
    rw [Real.dist_eq, step, step]
    refine (clip_lip _ _).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    have h (j : α) : |x j - y j| ≤ dist x y := by
      simpa only [Real.dist_eq] using dist_le_pi_dist x y j
    exact (P.value_lip G ε he h i).trans_eq (by ring)

/-- At an endpoint the dummy has zero length. If clipping occurred
at a fixed coordinate, the proposed residual there was zero already. -/
theorem exact_value {x : α → ℝ} (he : 0 ≤ ε) (hx : P.Trial x)
    (h : P.Compatible G ε x) (hf : P.step G ε x = x) (i : α) :
    P.retained i - x i = P.value G ε x i := by
  have hh : clip (P.retained i - P.value G ε x i) = x i := congrFun hf i
  by_cases hi : x i = 0 ∨ x i = 1
  · have hh' := P.value_radius G ε he hx h i
    have hz : radius (x i) = 0 := by rcases hi with h₁ | h₁ <;> norm_num [radius, h₁]
    rw [hz, mul_zero, abs_nonpos_iff] at hh'
    rw [hh', sub_zero, clip_eq (P.retained_range i)] at hh
    rw [hh', hh, sub_self]
  · unfold clip at hh
    rcases max_choice 0 (min 1 (P.retained i - P.value G ε x i)) with hu | hu
    · exact False.elim (hi (.inl (hh.symm.trans hu)))
    rw [hu] at hh
    rcases min_choice 1 (P.retained i - P.value G ε x i) with hv | hv
    · exact False.elim (hi (.inr (hh.symm.trans hv)))
    rw [hv] at hh
    linarith only [hh]

/-- The fixed point exists and is unique. Its residual is Lipschitz
for the full capped metric at its own positions, including the dummy. -/
theorem simultaneous (he : 0 ≤ ε) (he' : ε < 4)
    (h : ∀ x, P.Trial x → P.Compatible G ε x) :
    ∃ c, P.Correct G ε c ∧ P.step G ε c = c ∧
      ∀ y, P.step G ε y = y → y = c := by
  let H := P.contracts G ε he he'
  let c := ContractingWith.fixedPoint _ H
  have hc : P.step G ε c = c := H.fixedPoint_isFixedPt
  have ht : ∀ n : ℕ, P.Trial ((P.step G ε)^[n] P.birth) := by
    intro n
    induction n with
    | zero => exact P.initial
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact P.step_trial G ε (h _ ih)
  have htend := H.tendsto_iterate_fixedPoint P.birth
  have ht' : P.Trial c := by
    have point (i : α) := (continuous_apply i).continuousAt.tendsto.comp htend
    constructor
    · intro i
      exact isClosed_Icc.mem_of_tendsto (point i) (Filter.Eventually.of_forall
        (fun n => (ht n).range i))
    · intro i
      have hh : c i ∈ Metric.closedBall (P.birth i) (3 * P.R) := by
        refine Metric.isClosed_closedBall.mem_of_tendsto (point i)
          (Filter.Eventually.of_forall fun n => ?_)
        rw [Metric.mem_closedBall, Real.dist_eq]
        exact (ht n).nearby i
      rwa [Metric.mem_closedBall, Real.dist_eq] at hh
    · intro i hi
      exact isClosed_singleton.mem_of_tendsto (point i)
        (Filter.Eventually.of_forall fun n => (ht n).fixed i hi)
  have hh := h _ ht'
  refine ⟨c, ⟨ht', ?_, ?_⟩, hc, fun y hy => H.fixedPoint_unique hy⟩
  · intro i
    rw [P.exact_value G ε he ht' hh hc i]
    exact P.value_radius G ε he ht' hh i
  · intro i j
    rw [P.exact_value G ε he ht' hh hc i, P.exact_value G ε he ht' hh hc j]
    exact P.value_pair G ε he ht' hh i j

end Snapshot
end
end SFM.CenterUpdate
