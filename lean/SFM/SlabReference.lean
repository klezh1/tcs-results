module

public import SFM.SlabAssembly
public import SFM.Transport

/-!
# Exceptional slabs in a reference order

The candidate value, the preceding sets, and the threshold observations use
the same offset. The reference prices are assembled from actual atom bases.
A slab can have a large internal norm only when its minimum beats the
incumbent. On the retained event all its internal indicator contrasts vanish.
-/

@[expose] public section
namespace SFM.Slab
open Finset Interleave Posterior Widths
noncomputable section

variable {α ι σ β : Type*}

theorem norm_nonneg (b : α → ℝ) (S : Finset α) : 0 ≤ norm b S :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem pairing_bound (b z : α → ℝ) (S : Finset α) {c : ℝ}
    (hz : ∀ x ∈ S, |z x| ≤ c) : |∑ x ∈ S, b x * z x| ≤ norm b S * c := by
  rw [norm, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun x hx => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hz x hx) (abs_nonneg _)

theorem sum_cover [DecidableEq α] [DecidableEq ι] (A : ι → Finset α) (u : List ι)
    (hu : u.Nodup) (hp : u.Pairwise fun i j => Disjoint (A i) (A j)) (b : α → ℝ) :
    (∑ x ∈ cover A u, b x) = ∑ i ∈ u.toFinset, ∑ x ∈ A i, b x := by
  induction u with
  | nil => simp [cover]
  | cons i u ih =>
    obtain ⟨hi, hu⟩ := List.nodup_cons.mp hu
    obtain ⟨hd, hp⟩ := List.pairwise_cons.mp hp
    rw [cover, sum_union (head_disjoint A hd), List.toFinset_cons,
      sum_insert (by simpa using hi), ih hu hp]

theorem threshold_first (q : ι → ℝ) (t : ℝ) (u : List ι)
    (hu : u.Pairwise fun i j => q j ≤ q i) :
    ∃ v, u = u.filter (fun i => decide (t ≤ q i)) ++ v := by
  induction u with
  | nil => exact ⟨[], rfl⟩
  | cons i u ih =>
    obtain ⟨hs, hu⟩ := List.pairwise_cons.mp hu
    by_cases hi : t ≤ q i
    · obtain ⟨v, hv⟩ := ih hu
      exact ⟨v, by simp only [List.filter_cons, decide_eq_true hi, ↓reduceIte,
        List.cons_append, List.cons.injEq, true_and]; exact hv⟩
    · have he : (i :: u).filter (fun j => decide (t ≤ q j)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j hj hh
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hi (of_decide_eq_true hh)
        exact hi ((of_decide_eq_true hh).trans (hs j hj))
      exact ⟨i :: u, by rw [he, List.nil_append]⟩

theorem weighted_threshold [Fintype ι] [DecidableEq ι] (q g : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) :
    (∑ t ∈ cuts q, weight q t * ∑ i ∈ upperSet q t, g i) = ∑ i, q i * g i := by
  have hs (i : ι) : (∑ t ∈ cuts q, if i ∈ upperSet q t then weight q t else 0) = q i := by
    simp only [mem_upperSet]
    rw [← sum_filter, cuts, filter_filter]
    exact (sum_levelGap (by simp [cubeLevels]) (mem_cubeLevels q i) (hq i)).trans (sub_zero _)
  have he (S : Finset ι) : ∑ i ∈ S, g i = ∑ i, if i ∈ S then g i else 0 := by
    rw [sum_ite_mem, univ_inter]
  simp_rw [he, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← hs i, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  by_cases hi : i ∈ upperSet q t <;> simp [hi]

/-- One fixed public reference order, its surviving treated slabs and the
representative of each atom. All other labels are singleton atoms. -/
structure Layout (α ι σ : Type*) [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι] where
  A : ι → Finset α
  order : List ι
  nodup : order.Nodup
  all : order.toFinset = univ
  disjoint : order.Pairwise (fun i j => Disjoint (A i) (A j))
  full : cover A order = univ
  leader : ι → α
  inside : ∀ i, leader i ∈ A i
  rep : α → α
  same : ∀ i, ∀ x ∈ A i, rep x = leader i
  q : ι → ℝ
  lo : ∀ i, 0 ≤ q i
  hi : ∀ i, q i ≤ 1
  sorted : order.Pairwise (fun i j => q j ≤ q i)
  atoms : σ → List ι
  start : σ → Finset α
  interval : ∀ s, ∃ a c, order = a ++ (atoms s ++ c) ∧ start s = cover A a
  separate : ∀ s t, s ≠ t → Disjoint (cover A (atoms s)) (cover A (atoms t))
  outside : ∀ i, ∀ x ∈ A i, (∀ s, x ∉ cover A (atoms s)) → A i = {x}
  depth : ℕ
  length : ∀ s, (atoms s).length ≤ 2 ^ depth

variable [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β}

namespace Layout
variable (D : Layout α ι σ)

def region (s : σ) := cover D.A (D.atoms s)

def cut (t : ℝ) := cover D.A (D.order.filter fun i => decide (t ≤ D.q i))

def contrast (z : α → ℝ) (x : α) := z x - z (D.rep x)

def quotient (b : α → ℝ) (i : ι) := ∑ x ∈ D.A i, b x

theorem sum_atoms (g : α → ℝ) : (∑ x, g x) = ∑ i, ∑ x ∈ D.A i, g x := by
  simpa only [D.all, D.full] using sum_cover D.A D.order D.nodup D.disjoint g

theorem rep_pair (b z : α → ℝ) :
    (∑ x, b x * z (D.rep x)) = ∑ i, D.quotient b i * z (D.leader i) := by
  rw [D.sum_atoms]
  refine sum_congr rfl fun i _ => ?_
  rw [quotient, sum_mul]
  exact sum_congr rfl fun x hx => by rw [D.same i x hx]

theorem region_pairwise (s : σ) :
    (D.atoms s).Pairwise (fun i j => Disjoint (D.A i) (D.A j)) := by
  obtain ⟨a, c, he, _⟩ := D.interval s
  have hd := D.disjoint
  rw [he, List.pairwise_append, List.pairwise_append] at hd
  exact hd.2.1.1

theorem region_lift {f : Finset α → ℝ} {b : α → ℝ} (hb : IsLift D.A r f b ∅ D.order) (s : σ) :
    IsLift D.A r f b (D.start s) (D.atoms s) := by
  obtain ⟨a, c, he, hs⟩ := D.interval s
  rw [he, lift_append, empty_union, lift_append] at hb
  rw [hs]
  exact hb.2.1

theorem threshold_total {f : Finset α → ℝ} {b : α → ℝ}
    (hf : IsSubmodular f) (h0 : f ∅ = 0) (hb : IsLift D.A r f b ∅ D.order) (t : ℝ) :
    f (D.cut t) = ∑ i ∈ upperSet D.q t, D.quotient b i := by
  let p := fun i => decide (t ≤ D.q i)
  obtain ⟨v, hv⟩ := threshold_first D.q t D.order D.sorted
  rw [hv, lift_append] at hb
  have hu := D.disjoint.filter p
  have he := lift_total D.A r hf hu hb.1
  rw [empty_union, h0, sub_zero] at he
  rw [← show (D.order.filter p).toFinset = upperSet D.q t by
    ext i; simp [p, List.toFinset_filter, D.all]]
  exact he.symm.trans (sum_cover D.A _ (D.nodup.filter p) hu b)

end Layout

omit [Fintype α] [Fintype ι] [DecidableEq ι] in
theorem mem_cover_iff (A : ι → Finset α) (u : List ι) (x : α) :
    x ∈ cover A u ↔ ∃ i ∈ u, x ∈ A i := by
  induction u with
  | nil => simp [cover]
  | cons i u ih => simp [cover, ih]

namespace Layout
variable [Fintype σ] (D : Layout α ι σ)

def treated : Finset α := univ.biUnion D.region

def pairing (b z : α → ℝ) (s : σ) : ℝ := ∑ x ∈ D.region s, b x * D.contrast z x

theorem outside_slab (i : ι) {x : α} (hi : x ∈ D.A i) (hx : x ∉ D.treated) :
    D.A i = {x} :=
  D.outside i x hi (fun s hs => hx (mem_biUnion.mpr ⟨s, mem_univ s, hs⟩))

theorem outside_rep {x : α} (hx : x ∉ D.treated) : D.rep x = x := by
  obtain ⟨i, _, hi⟩ := (mem_cover_iff D.A D.order x).mp (D.full.symm ▸ mem_univ x)
  rw [D.same i x hi]
  have hm := D.inside i
  rwa [D.outside_slab i hi hx, mem_singleton] at hm

theorem sum_regions (g : α → ℝ) :
    (∑ x ∈ D.treated, g x) = ∑ s, ∑ x ∈ D.region s, g x :=
  sum_biUnion (fun s _ t _ hst => D.separate s t hst)

theorem sum_pairing (b z : α → ℝ) :
    (∑ s, D.pairing b z s) = ∑ x, b x * D.contrast z x := by
  unfold pairing
  rw [← D.sum_regions]
  apply sum_subset (subset_univ _)
  intro x _ hx
  simp only [contrast, D.outside_rep hx, sub_self, mul_zero]

theorem outside_norm (b : α → ℝ) : norm b D.treatedᶜ ≤ ∑ i, |D.quotient b i| := by
  have he : norm b D.treatedᶜ = ∑ x, if x ∈ D.treatedᶜ then |b x| else 0 := by
    rw [norm, sum_ite_mem, univ_inter]
  rw [he, D.sum_atoms]
  refine sum_le_sum fun i _ => ?_
  by_cases hm : ∃ x ∈ D.A i, x ∈ D.treatedᶜ
  · obtain ⟨x, hx, hc⟩ := hm
    rw [quotient, D.outside_slab i hx (mem_compl.mp hc), sum_singleton, sum_singleton,
      ite_eq_left hc]
  · have hz : ∀ x ∈ D.A i, x ∉ D.treatedᶜ := fun x hx hc => hm ⟨x, hx, hc⟩
    exact (sum_eq_zero (fun x hx => ite_eq_right (hz x hx))).le.trans (abs_nonneg _)

end Layout

/-- Data of one world at a visit. The incumbent can come from before the
current restriction, so only its cost and comparison inequalities are used. -/
structure Visit (D : Layout α ι σ) (r : α ↪ β) where
  f : Finset α → ℝ
  submodular : IsSubmodular f
  normalized : f ∅ = 0
  b : α → ℝ
  lift : IsLift D.A r f b ∅ D.order
  X : Finset α
  minimizer : IsMinimizer f X
  U : ℝ
  feasible : f X ≤ U
  observed : ∀ t, 0 < t → t ≤ 1 → U ≤ f (D.cut t)
  endpoints : ∀ s, U ≤ f (D.start s) ∧ U ≤ f (D.start s ∪ D.region s)
  L : σ → ℝ
  widths : ∀ s, WidthLe D.A f (D.start s) (D.atoms s) (L s)

namespace Visit
variable (v : Visit D r)

def minimum (s : σ) := slabMin D.A v.f (D.start s) (D.atoms s)
def allowance (s : σ) := cap D.A v.f (D.start s) (D.atoms s) v.U D.depth (v.L s)
def endpointCost (s : σ) := v.f (D.start s) + v.f (D.start s ∪ D.region s) - 2 * v.U
def g (i : ι) := D.quotient v.b i
def score := ∑ i, D.q i * v.g i
def gap := v.score - v.f v.X
def slack := v.f v.X - ∑ x ∈ v.X, v.b x
def low [Fintype σ] := univ.filter fun s => v.minimum s < v.U

/-- At a retained input, every atom of a low slab agrees with its representative. -/
def Retained [Fintype σ] : Prop :=
  ∀ s ∈ v.low, ∀ x ∈ D.region s, bit v.X x = bit v.X (D.rep x)

theorem base : IsBase v.f v.b :=
  lift_isBase D.A r v.submodular v.normalized D.disjoint D.full v.lift

theorem incumbent_le_score : v.U ≤ v.score := by
  unfold score
  rw [← weighted_threshold D.q v.g D.lo]
  calc
    _ = (∑ t ∈ cuts D.q, weight D.q t) * v.U := by rw [sum_weight D.hi, one_mul]
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (weight_pos ht).le
      have h := v.observed t (mem_filter.mp ht).2 (cubeLevels_le_one D.hi (mem_filter.mp ht).1)
      exact h.trans_eq (D.threshold_total v.submodular v.normalized v.lift t)

theorem gap_nonneg : 0 ≤ v.gap :=
  sub_nonneg.mpr (v.feasible.trans v.incumbent_le_score)

theorem slack_nonneg : 0 ≤ v.slack := sub_nonneg.mpr (v.base.1 v.X)

theorem width_nonneg (s : σ) : 0 ≤ v.L s := Slab.width_nonneg D.A (v.widths s)

theorem endpoint_nonneg (s : σ) : 0 ≤ v.endpointCost s := by
  unfold endpointCost
  linarith only [(v.endpoints s).1, (v.endpoints s).2]

theorem allowance_eq (s : σ) : v.allowance s = v.endpointCost s + 2 * D.depth * v.L s := rfl

theorem allowance_nonneg (s : σ) : 0 ≤ v.allowance s := by
  rw [v.allowance_eq]
  exact add_nonneg (v.endpoint_nonneg s)
    (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg _)) (v.width_nonneg s))

theorem norm_le (s : σ) :
    norm v.b (D.region s) ≤ v.allowance s + 2 * max (v.U - v.minimum s) 0 :=
  reference_norm D.A r v.submodular (D.length s) (D.region_pairwise s)
    (v.widths s) (D.region_lift v.lift s) v.U

theorem norm_le_of_regular [Fintype σ] {s : σ} (hs : s ∉ v.low) :
    norm v.b (D.region s) ≤ v.allowance s := by
  have hmin : v.U ≤ v.minimum s := le_of_not_gt fun h => hs (mem_filter.mpr ⟨mem_univ _, h⟩)
  simpa only [max_eq_right (sub_nonpos.mpr hmin), mul_zero, add_zero] using v.norm_le s

theorem low_of_exceptional [Fintype σ] {s : σ} (hs : v.allowance s < norm v.b (D.region s)) :
    s ∈ v.low := by
  by_contra h
  exact hs.not_ge (v.norm_le_of_regular h)

theorem norm_le_gap (s : σ) : norm v.b (D.region s) ≤ v.allowance s + 2 * v.gap := by
  have hm : v.f v.X ≤ v.minimum s := le_slabMin D.A v.minimizer _ _
  have hmax : max (v.U - v.minimum s) 0 ≤ v.gap :=
    max_le (sub_le_sub v.incumbent_le_score hm) v.gap_nonneg
  exact (v.norm_le s).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmax two_pos.le))

end Visit

namespace Visit
variable (v : Visit D r)

def quotientNorm := ∑ i, |v.g i|

theorem quotientNorm_nonneg : 0 ≤ v.quotientNorm := sum_nonneg fun _ _ => abs_nonneg _

theorem quotientTerm_bound :
    (∑ i, v.g i * (D.q i - bit v.X (D.leader i))) ≤ v.quotientNorm := by
  refine sum_le_sum fun i _ => ?_
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_self _ (bit_nonneg _ _)).trans (D.hi i),
    (sub_le_self _ (D.lo i)).trans (bit_le_one _ _)⟩

variable [Fintype σ]

def total := ∑ s, v.allowance s

theorem total_nonneg : 0 ≤ v.total := sum_nonneg fun s _ => v.allowance_nonneg s

theorem internal_bound (good : v.Retained) (s : σ) :
    |D.pairing v.b (bit v.X) s| ≤ v.allowance s := by
  by_cases hs : s ∈ v.low
  · have he : D.pairing v.b (bit v.X) s = 0 := by
      refine sum_eq_zero fun x hx => ?_
      rw [Layout.contrast, good s hs x hx, sub_self, mul_zero]
    rw [he, abs_zero]
    exact v.allowance_nonneg s
  · have hc (x : α) (_ : x ∈ D.region s) : |D.contrast (bit v.X) x| ≤ 1 :=
      Pressure.disagreement_le_one _ _ _
    exact (pairing_bound v.b _ _ hc).trans ((mul_one _).le.trans (v.norm_le_of_regular hs))

theorem reference_identity :
    v.gap + v.slack =
      (∑ i, v.g i * (D.q i - bit v.X (D.leader i))) - ∑ s, D.pairing v.b (bit v.X) s := by
  have he : (∑ x, v.b x * bit v.X x) = ∑ x ∈ v.X, v.b x := by
    simp only [bit, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
  rw [D.sum_pairing]
  simp only [Layout.contrast, mul_sub, sum_sub_distrib, he, D.rep_pair, gap, slack, score, g,
    mul_comm (D.q _)]
  ring

/-- The exceptional part of the internal pairing vanishes before any
expectation is taken. This estimate does not need the tail bound. -/
theorem uniform (good : v.Retained) :
    0 ≤ v.gap ∧ v.gap ≤ v.gap + v.slack ∧ v.gap + v.slack ≤ v.quotientNorm + v.total := by
  refine ⟨v.gap_nonneg, le_add_of_nonneg_right v.slack_nonneg, ?_⟩
  rw [v.reference_identity, sub_eq_add_neg]
  apply add_le_add v.quotientTerm_bound
  exact (neg_le_abs _).trans ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun s _ => v.internal_bound good s))

theorem gap_bound (good : v.Retained) : v.gap ≤ v.quotientNorm + v.total :=
  (v.uniform good).2.1.trans (v.uniform good).2.2

theorem zero_of_zero_prices (good : v.Retained) (hg : ∀ i, v.g i = 0) (hA : v.total = 0) :
    v.U = v.f v.X := by
  have hz : v.quotientNorm = 0 := by simp [quotientNorm, hg]
  have h := v.gap_bound good
  rw [hz, hA, zero_add, gap] at h
  exact le_antisymm (v.incumbent_le_score.trans (sub_nonpos.mp h)) v.feasible

theorem treated_norm :
    norm v.b D.treated ≤ v.total + 2 * v.low.card * v.gap := by
  classical
  rw [norm, D.sum_regions]
  calc
    _ ≤ ∑ s, (v.allowance s + if s ∈ v.low then 2 * v.gap else 0) := by
      refine sum_le_sum fun s _ => ?_
      split
      next => exact v.norm_le_gap s
      next h => rw [add_zero]; exact v.norm_le_of_regular h
    _ = _ := by
      rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, total]
      ring

theorem full_norm :
    norm v.b univ ≤ v.quotientNorm + v.total + 2 * v.low.card * v.gap := by
  have he := sum_compl_add_sum D.treated (fun x => |v.b x|)
  rw [norm, ← he, add_assoc]
  exact add_le_add (D.outside_norm v.b) v.treated_norm

end Visit

/-! ## The dummy vertex and the common measured scale -/

def balanced (g : ι → ℝ) : Option ι → ℝ
  | none => -∑ i, g i
  | some i => g i

omit [DecidableEq ι] in
theorem balanced_total (g : ι → ℝ) : ∑ x, balanced g x = 0 := by
  rw [Fintype.sum_option]
  simp only [balanced, neg_add_cancel]

/-- The four positive scales include a lower bound `2δ` for distinct costs
in the augmented transport problem. -/
structure Scale (ι : Type*) where
  w : ℝ
  g₀ : ℝ
  κ : ℝ
  δ : ℝ
  w_pos : 0 < w
  g₀_pos : 0 < g₀
  κ_pos : 0 < κ
  δ_pos : 0 < δ
  cost : Option ι → Option ι → ℝ
  nonneg : ∀ i j, 0 ≤ cost i j
  separated : ∀ i j, i ≠ j → 2 * δ ≤ cost i j

omit [DecidableEq ι] in
/-- The dual potential with signs given by the quotient prices charges both
ends of a transport, including the dummy. -/
theorem transport_lower (s : Scale ι) (g : ι → ℝ) :
    s.δ * (∑ i, |g i|) ≤ Transport.W s.cost (balanced g) := by
  let z : Option ι → ℝ := fun x => match x with
    | none => 0
    | some i => if 0 ≤ g i then s.δ else -s.δ
  have hz (x : Option ι) : |z x| ≤ s.δ := by
    cases x with
    | none => simpa [z] using s.δ_pos.le
    | some i =>
      by_cases hi : 0 ≤ g i <;> simp [z, hi, abs_of_pos s.δ_pos]
  have hfeas (i j) : |z i - z j| ≤ s.cost i j := by
    by_cases h : i = j
    · subst j; simpa using s.nonneg i i
    exact (abs_sub _ _).trans ((add_le_add (hz i) (hz j)).trans
      ((two_mul s.δ).symm.le.trans (s.separated i j h)))
  refine le_trans (le_of_eq ?_) (Transport.dot_le_W s.nonneg (balanced_total g) hfeas)
  rw [Fintype.sum_option]
  simp only [z, balanced, zero_mul, zero_add, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  next hi => rw [abs_of_nonneg hi]
  next hi => rw [abs_of_neg (lt_of_not_ge hi), neg_mul, mul_neg]

namespace Visit
variable [Fintype σ] (v : Visit D r) (s : Scale ι)

/-- All components of the measured scale use the same input. -/
def theta (B M : ℝ) :=
  B + s.w * (∑ a, v.L a) + s.g₀ * (∑ a, v.endpointCost a) + s.κ * M

def factor (D : Layout α ι σ) (s : Scale ι) :=
  (s.κ * s.δ)⁻¹ + s.g₀⁻¹ + 2 * D.depth * s.w⁻¹

theorem total_eq :
    v.total = (∑ a, v.endpointCost a) + 2 * D.depth * (∑ a, v.L a) := by
  simp only [total, allowance_eq, sum_add_distrib, mul_sum]

theorem scale_bound {B M : ℝ} (hB : 0 ≤ B)
    (hM : Transport.W s.cost (balanced v.g) ≤ M) :
    v.quotientNorm + v.total ≤ factor D s * v.theta s B M := by
  have hY : s.δ * v.quotientNorm ≤ M := (transport_lower s v.g).trans hM
  have hmn := (mul_nonneg s.δ_pos.le v.quotientNorm_nonneg).trans hY
  have hw := mul_nonneg s.w_pos.le (sum_nonneg fun a (_ : a ∈ univ) => v.width_nonneg a)
  have hg := mul_nonneg s.g₀_pos.le (sum_nonneg fun a (_ : a ∈ univ) => v.endpoint_nonneg a)
  have hk := mul_nonneg s.κ_pos.le hmn
  have hy : v.quotientNorm ≤ (s.κ * s.δ)⁻¹ * v.theta s B M := by
    rw [le_inv_mul_iff₀ (mul_pos s.κ_pos s.δ_pos), mul_assoc, theta]
    linarith only [hB, hw, hg, mul_le_mul_of_nonneg_left hY s.κ_pos.le]
  have ha : (∑ a, v.endpointCost a) ≤ s.g₀⁻¹ * v.theta s B M := by
    rw [le_inv_mul_iff₀ s.g₀_pos, theta]
    linarith only [hB, hw, hk]
  have hl : (∑ a, v.L a) ≤ s.w⁻¹ * v.theta s B M := by
    rw [le_inv_mul_iff₀ s.w_pos, theta]
    linarith only [hB, hg, hk]
  rw [v.total_eq, factor]
  linarith only [hy, ha, mul_le_mul_of_nonneg_left hl
    (mul_nonneg (show (0 : ℝ) ≤ 2 from two_pos.le) (Nat.cast_nonneg D.depth))]

/-- Exact vanishing, with no division by the scale and no tail-count hypothesis.
The calibrated inequalities force the quotient prices and all measured
allowances to vanish. Unanimity then suffices on the low slabs. -/
theorem zero_scale {B M : ℝ} (hB : 0 ≤ B)
    (hM : Transport.W s.cost (balanced v.g) ≤ M)
    (good : v.Retained) (hz : v.theta s B M = 0) :
    (∀ i, v.g i = 0) ∧ v.total = 0 ∧ v.U = v.f v.X := by
  have h := v.scale_bound s hB hM
  rw [hz, mul_zero] at h
  obtain ⟨hy, ha⟩ := (add_eq_zero_iff_of_nonneg v.quotientNorm_nonneg v.total_nonneg).mp
    (le_antisymm h (add_nonneg v.quotientNorm_nonneg v.total_nonneg))
  have hg (i : ι) : v.g i = 0 := by
    have hn : ∀ j ∈ univ, 0 ≤ |v.g j| := fun _ _ => abs_nonneg _
    exact abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp hy i (mem_univ i))
  exact ⟨hg, ha, v.zero_of_zero_prices good hg ha⟩

/-- The scale is input dependent. All ratios here are bounded pointwise before
forming any posterior averages. -/
theorem positive_scale {B M : ℝ} (hB : 0 ≤ B)
    (hM : Transport.W s.cost (balanced v.g) ≤ M)
    (good : v.Retained) (hz : 0 < v.theta s B M) {N : ℕ} (htail : v.low.card ≤ N) :
    (v.gap + v.slack) / v.theta s B M ≤ factor D s ∧
    norm v.b univ / v.theta s B M ≤ (1 + 2 * N) * factor D s := by
  have h := v.scale_bound s hB hM
  have hg := (v.gap_bound good).trans h
  have hn : (v.low.card : ℝ) ≤ N := Nat.cast_le.mpr htail
  refine ⟨(div_le_iff₀ hz).mpr ((v.uniform good).2.2.trans h), (div_le_iff₀ hz).mpr ?_⟩
  apply v.full_norm.trans
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn two_pos.le) v.gap_nonneg
  have hh := mul_le_mul_of_nonneg_left hg (mul_nonneg two_pos.le (Nat.cast_nonneg N))
  linarith only [h, hm, hh]

end Visit

end
end SFM.Slab
