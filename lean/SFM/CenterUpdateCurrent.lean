module

public import SFM.CenterUpdateAngles
public import SFM.CenterUpdateTree
public import SFM.CenterUpdateExpose

/-!
# The deterministic data at a live visit

The three visits use a common finite sample space. Their masses,
predicates and observations need not coincide. The center is installed
using only the reset visit and is reused by the current visit.
-/

@[expose] public section
namespace SFM.CenterUpdate
open Finset Budget EpochCounts
open scoped Classical
noncomputable section

variable {V Ω σ κ : Type*} [Fintype V] [Fintype Ω] [Fintype κ] {s : Scale}

/-- Positive distances after the conditional checks. -/
def Visit.Floor (v : Visit V Ω) (s : Scale) :=
  ∀ i j, v.raw i j ≠ 0 → s.p (-32000064) ≤ v.raw i j

/-- Parameters common to one reset interval. The lower bounds on
distances are checks on the input posterior, prior to rounding. -/
structure Current (s : Scale) (V Ω σ κ : Type*) [Fintype V] [Fintype Ω] [Fintype κ] where
  birth : Visit V Ω
  reset : Visit V Ω
  now : Visit V Ω
  lo : V
  hi : V
  bits₀ : birth.Ends lo hi
  bits₁ : reset.Ends lo hi
  bits : now.Ends lo hi
  coeff : Coefficients s birth
  supports : Supports V κ
  priority : V → ℕ
  marks : Finset V
  free₀ : lo ∉ marks
  free₁ : hi ∉ marks
  high : ∀ t, s.p (-960000) < supports.r t → ∀ i ∉ supports.exterior t, i ∈ marks
  base_fresh : birth.Fresh reset (s.p (-4))
  base_mass : 1-reset.z ≤ s.p (-31360000)
  base_off : birth.Off reset marks (s.p (-960000))
  base_lower : reset.Floor s
  mass : 1-now.z ≤ s.p (-31360000)
  fresh : birth.Fresh now (s.p (-4))
  off : birth.Off now marks (s.p (-960000))
  lower : now.Floor s
  stored : reset.Stored now (s.p (-960000))
  intervals : Slabs σ birth.p (s.p (-31999680)) (s.p (-32000704))
  small : ∀ z, ((intervals.labels z).card : ℝ) ≤ s.p 32000
  rounding : Rounding (s.p (-32000383))
  c : V → ℝ
  correct : (now.snapshot birth marks mass).Correct (coeff.frozen reset priority supports)
    (2 * (s.p (-3) / 16)) c

namespace Current
variable (H : Current s V Ω σ κ)

def setup {u w v : Visit V Ω} {lo hi : V} (hu : u.Ends lo hi)
    (hw : w.Ends lo hi) (hv : v.Ends lo hi)
    (A : Coefficients s u) (priority : V → ℕ) (Z : Finset V)
    (hl : lo ∉ Z) (hh : hi ∉ Z)
    {S T : Supports V κ} (hZ : ∀ t, s.p (-960000) < T.r t → ∀ i ∉ T.exterior t, i ∈ Z)
    (hw' : Ready A w S (s.p (-3)/16)) (hv' : Ready A v T (s.p (-3)/16))
    (hm : u.Off w Z (s.p (-960000))) (hm' : u.Off v Z (s.p (-960000)))
    (hw₀ : w.Floor s) (hv₀ : v.Floor s) (hs : w.Stored v (s.p (-960000)))
    (hf : S.r = T.r) (ho : ∀ k, s.p (-960000) < S.r k → S.exterior k = T.exterior k)
    (B : Slabs σ u.p (s.p (-31999680)) (s.p (-32000704)))
    (hb : ∀ z, ((B.labels z).card : ℝ) ≤ s.p 32000)
    (round : Rounding (s.p (-32000383))) (he : 32*s.p (-4) ≤ s.p (-3)/16) :
    Current s V Ω σ κ :=
  have : Nonempty V := ⟨lo⟩
  have he' : s.p (-3)/16 ≤ 1/16 := by linarith only [s.small (show (-3 : ℤ) < 0 by decide)]
  let install := hw'.install priority Z hu hw hl hh hm he he'
  let c := install.choose
  have good := (hw'.retain priority Z hw hv hv' hs hf ho
    (by linarith only [he,s.nn (-4)]) he' install.choose_spec.1).1
  ⟨u,w,v,lo,hi,hu,hw,hv,A,T,priority,Z,hl,hh,hZ,hw'.fresh,hw'.reject,hm,hw₀,
    hv'.reject,hv'.fresh,hm',hv₀,hs,B,hb,round,c,good⟩

def G := H.coeff.frozen H.reset H.priority H.supports

def tag := H.intervals.tag H.marks (s.p (-31360000))

def score := H.intervals.score H.marks (s.p (-31360000)) H.c

def q := H.intervals.angle H.marks (s.p (-31360000)) H.c H.rounding.toReal

def M := H.G.metric H.q

def e (i : V) := H.now.q i - H.c i

def live (i : V) := 0 < H.now.q i ∧ H.now.q i < 1

def treated (i : V) := H.tag i ≠ none

theorem trial : Positions H.birth.p H.marks (s.p (-31360000)) H.c :=
  H.correct.toTrial.positions

theorem score_range (i : V) : 0 ≤ H.score i ∧ H.score i ≤ 1 :=
  H.intervals.score_range H.trial i

theorem rounded (i : V) : |H.q i - H.score i| ≤ s.p (-32000383) :=
  H.rounding.close _ (H.score_range i).1 (H.score_range i).2

theorem q_range (i : V) : 0 ≤ H.q i ∧ H.q i ≤ 1 :=
  H.intervals.angle_range H.rounding H.trial i

theorem q_near (i : V) : |H.c i - H.q i| ≤ 2 * s.p (-31999680) :=
  H.intervals.angle_all H.rounding H.trial (s.mono (by decide)) (s.mono (by decide)) i

theorem q_birth (i : V) : |H.q i - H.birth.p i| ≤ 5 * s.p (-31360000) := by
  have hh := H.q_near i
  rw [abs_sub_comm] at hh
  linarith only [abs_sub_le (H.q i) (H.c i) (H.birth.p i),hh,H.trial.nearby i,
    s.mono (show (-31999680 : ℤ) ≤ -31360000 by decide)]

theorem tag_free {i : V} (h : H.treated i) : i ∉ H.marks := by
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp h
  exact H.intervals.unmarked (s.nn _) (H.intervals.tag_some.mp hz)

theorem gap_zero (i j : V) : H.now.raw i j = 0 ↔ H.reset.raw i j = 0 :=
  H.reset.stored_zero H.now (H.base_mass.trans (reject_small s))
    (H.mass.trans (reject_small s)) (b_small s) H.stored i j

theorem identified {i j : V} (h : H.now.raw i j = 0) : H.c i = H.c j := by
  have hp := H.now.q_gap i j
  rw [h,abs_nonpos_iff,sub_eq_zero] at hp
  exact H.correct.identified (by have := s.nn (-3); positivity)
    (by linarith only [s.small (show (-3 : ℤ) < 0 by decide)]) hp
    (H.coeff.equal_base _ _ _ ((H.gap_zero i j).mp h)) ((H.gap_zero i j).mp h)

theorem interior {i : V} (h : H.live i) : H.birth.p i ≠ 0 ∧ H.birth.p i ≠ 1 := by
  have h₁ := H.birth.fresh_range H.now H.fresh (xi_small s) i
  have ht (j : V) (hj : H.birth.d i j = 0) : H.now.raw i j = 0 := by
    have hh := H.now.g_le_d i j
    have hn := (h₁ j).2
    rw [hj,mul_zero] at hn
    exact div_eq_zero_iff.mpr (Or.inl (le_antisymm (hh.trans hn)
      (by rw [← H.now.mul_gap]; exact mul_nonneg H.now.zpos.le (H.now.raw_nn i j))))
  constructor
  · intro h'
    exact h.1.ne' (((H.bits.retained_edges i).1.symm).trans
      (ht H.lo ((H.bits₀.ordinary_edges i).1.trans h')))
  · intro h'
    have ha := ht H.hi ((H.bits₀.ordinary_edges i).2.trans (sub_eq_zero.mpr h'.symm))
    rw [(H.bits.retained_edges i).2] at ha
    linarith only [ha,h.2]

theorem live_floor {i : V} (h : H.live i) :
    s.p (-32000064) ≤ min (H.now.q i) (1-H.now.q i) := by
  have hl := H.lower i H.lo
  have hu := H.lower i H.hi
  rw [(H.bits.retained_edges i).1] at hl
  rw [(H.bits.retained_edges i).2] at hu
  exact le_min (hl h.1.ne') (hu (sub_pos.mpr h.2).ne')

theorem discount_le_base (i j : V) : discount s (H.reset.raw i j) ≤ H.G.base i j :=
  discount_offset s (fun l => H.coeff.nn (H.reset.rep H.priority l)) H.reset.raw_pseudo i j

theorem base_le (i j : V) : H.G.base i j ≤ H.M i j :=
  (le_add_of_nonneg_right (by positivity)).trans (H.G.base_le _ i j)

theorem floor {i j : V} (h : H.now.raw i j ≠ 0) : s.p (-32000320) ≤ H.M i j :=
  (Sparse.discount_floor s (H.base_lower i j (mt (H.gap_zero i j).mpr h))).trans
    ((H.discount_le_base i j).trans (H.base_le i j))

theorem short {i j : V} (h : H.M i j ≤ s.p (-31999679) / 4) :
    H.reset.raw i j ≤ s.p (-31168000) := by
  have ht : s.p (-31999679) / 4 < s.p (-31968000) := by
    linarith only [s.positive (-31999679),s.mono (show (-31999679 : ℤ) ≤ -31968000 by decide)]
  exact discount_invert s (((H.discount_le_base i j).trans (H.base_le i j)).trans_lt (h.trans_lt ht))

theorem active_distance (i j : V) :
    |H.e i - H.e j| ≤ 2 * (s.p (-3) / 16) * H.G.metric H.c i j :=
  H.correct.direct (by have := s.nn (-3); positivity) i j

theorem active_radius (i : V) : |H.e i| ≤ 2 * (s.p (-3) / 16) * radius (H.c i) :=
  H.correct.endpoint i

theorem short_low {i j : V} (h : H.M i j ≤ s.p (-31999679) / 4) (k : κ) :
    H.G.scaled k i j ≤ H.G.base i j ∨ ∀ l ∉ H.G.outside k, l ∈ H.marks := by
  rcases le_or_gt (H.supports.r k) (s.p (-960000)) with hk | hk
  · left
    exact (mul_le_mul_of_nonneg_right (hk.trans (s.mono (show (-960000 : ℤ) ≤ -800000 by decide)))
      (H.reset.raw_nn i j)).trans ((discount_short s (H.reset.raw_nn i j)
      ((H.short h).trans (s.mono (by decide)))).trans (H.discount_le_base i j))
  · exact Or.inr (H.high k hk)

end Current
end
end SFM.CenterUpdate

