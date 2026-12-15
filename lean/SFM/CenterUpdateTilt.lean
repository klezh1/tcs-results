module

public import SFM.CenterUpdateReserve
public import SFM.LiveProgressEmbedding

/-!
# Installing the slab and transport geometry

The mesh, comparison positions, representative shifts, full transport
cost, internal contrasts, boundaries and masks are all derived from the
current retained distribution and its fixed center. The separating
fields are supplied independently of these constructions.
-/

@[expose] public section
namespace SFM.CenterUpdate.Current.Active
open Finset Budget Layers SlabSlack Competitor
open scoped Classical
noncomputable section

variable {V Ω σ κ α F : Type*} [Fintype V] [Fintype Ω] [Fintype κ] {s : Scale}
    {H : Current s V Ω σ κ} [Fintype α] [DecidableEq α] (P : H.Active α)

theorem internal {i : P.Index} {x y : α} (hx : x ∈ P.members i) (hy : y ∈ P.members i) :
    |H.e (P.vertex x) - H.e (P.vertex y)| ≤ 9 * s.p (-32608000) := by
  cases ht : H.tag (P.mark i) with
  | none =>
    rw [P.marked_none ht,mem_singleton] at hx hy
    rw [hx,hy,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (s.nn _)
  | some z =>
    have hx' : H.treated (P.vertex x) := Option.ne_none_iff_exists'.mpr
      ⟨_,(P.member_tag hx).trans ht⟩
    have hy' : H.treated (P.vertex y) := Option.ne_none_iff_exists'.mpr
      ⟨_,(P.member_tag hy).trans ht⟩
    exact (H.within (P.live x) (P.live y) (H.tag_free hx') (H.tag_free hy')).1
      (P.diameter ht hx hy)

theorem contrast (x : α) :
    |P.layout.contrast (P.individual - P.retained) x| ≤ s.p (-32607999) := by
  have hx : x ∈ P.members (P.atom x) := P.mem_atom.mpr rfl
  have hh := P.internal (P.inside _) hx
  change |H.c (P.vertex x) - H.now.q (P.vertex x) -
    (H.c (P.mark (P.atom x)) - H.now.q (P.mark (P.atom x)))| ≤ _
  change |H.e (P.mark (P.atom x)) - H.e (P.vertex x)| ≤ _ at hh
  unfold Current.e at hh
  rw [show H.c (P.vertex x) - H.now.q (P.vertex x) -
    (H.c (P.mark (P.atom x)) - H.now.q (P.mark (P.atom x))) =
    H.now.q (P.mark (P.atom x)) - H.c (P.mark (P.atom x)) -
    (H.now.q (P.vertex x) - H.c (P.vertex x)) by ring]
  linarith only [hh,s.nn (-32608000),
    s.step_le (show (-32608000 : ℤ) < -32607999 by decide)]

theorem owner_value (x : α) : P.value (SlabSlack.owner P.layout x) = H.score (P.vertex x) :=
  (P.member_score (owner_mem P.layout x)).symm

theorem rounded_gap (i j : P.Index) :
    |(P.value - P.layout.q) i - (P.value - P.layout.q) j| ≤ 32*s.p (-1) * P.metric i j :=
  (P.rounding i j).trans (mul_le_mul_of_nonneg_right
    (by linarith only [s.mono (show (-3 : ℤ) ≤ -1 by decide),s.nn (-3)])
    (P.metric_pseudo.nonneg i j))

variable [Fintype σ] [Fintype F] [Nonempty F]

/-- The reserve always uses the full transport cost. The measurement
scale can use any other cost subject to its own hypotheses. -/
def geometry (t : Slab.Scale P.Index) (hw : t.w = s.p (-31999680))
    (hg : t.g₀ = s.p (-32000704)) (hk : t.κ = s.p (-1025))
    (E : LiveProgress.Embedding P.metric F (32*s.p (-1))) :
    SlabSlack.Geometry P.layout t P.retained F where
  d := Nat.clog 2 (Fintype.card P.Index)
  length := P.order_length.le.trans (Nat.le_pow_clog (by decide) _)
  metric := P.metric
  pseudo := P.metric_pseudo
  fields := E.fields
  distortion := E.distortion
  distortion_ge := E.distortion_ge
  separates := E.separates
  radius := E.radius
  positive := E.positive
  radius_le := E.radius_le
  η := 32*s.p (-1)
  slope := E.slope
  radix := E.radix
  c := P.individual
  a := P.low
  u := P.high
  ordered := P.ordered
  contains _ _ hx := P.contains hx
  lower := P.lower
  upper := P.upper
  q' := P.value
  C := 8
  nonneg := by norm_num
  mid z := H.intervals.mid z
  lo z := H.intervals.lo z
  hi z := H.intervals.hi z
  ranges := P.ranges
  span z := by rw [hw]; linarith only [H.intervals.narrow z,H.intervals.width]
  rounding := P.rounded_gap
  boundary := H.boundary
  guards := by rw [hg]; exact P.guards
  cost := P.cost
  ε := s.p (-2)
  τ := s.p (-31999679)/4
  reserve := by rw [hw,hg,hk]; exact P.reserve
  inside x _ := by
    rw [P.owner_value,hw]
    exact (H.score_near (P.vertex x)).trans (by linarith only [s.nn (-31999680)])
  outside x hx := by
    rw [P.owner_value]
    exact H.tag_none (mt (P.treated x).mpr hx)
  contrastError := s.p (-32607999)
  contrast_nn := s.nn _
  contrast x _ := P.contrast x
  lip := s.p (-3)
  lip_nn := s.nn _
  transport := P.transport

def fullGeometry (E : LiveProgress.Embedding P.metric F (32*s.p (-1))) :
    SlabSlack.Geometry P.layout P.scale P.retained F :=
  P.geometry P.scale rfl rfl rfl E

end
end SFM.CenterUpdate.Current.Active
