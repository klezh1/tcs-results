module

public import SFM.CenterUpdateLayout

/-!
# True endpoints, masks and guards

A boundary half-open interval can meet at most one lower and one
upper endpoint of the disjoint slabs. This establishes the overlap
bound even for adjacent slabs with a common boundary.
-/

@[expose] public section
namespace SFM.CenterUpdate.Current
open Finset Budget Interleave Slab Competitor
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type*} [Fintype V] [Fintype Ω] [Fintype κ] {s : Budget.Scale}
    {H : Current s V Ω σ κ}

def boundary (H : Current s V Ω σ κ) (e : H.Survivor × Bool) :=
  if e.2 then H.intervals.lo e.1 else H.intervals.hi e.1

theorem boundary_start (e : H.Survivor × Bool) : 0 ≤ H.boundary e - s.p (-32000704) := by
  have hw := s.step_le (show (-32000704 : ℤ) < -31999680 by decide)
  unfold boundary
  split <;> linarith only [H.intervals.lower e.1,H.intervals.wide e.1,hw,s.nn (-32000704)]

theorem boundary_stop (e : H.Survivor × Bool) : H.boundary e + s.p (-32000704) ≤ 1 := by
  have hw := s.step_le (show (-32000704 : ℤ) < -31999680 by decide)
  unfold boundary
  split <;> linarith only [H.intervals.upper e.1,H.intervals.wide e.1,hw,s.nn (-32000704)]

theorem boundary_unique {t : ℝ} {a b : H.Survivor × Bool}
    (ha : H.boundary a - s.p (-32000704) < t ∧ t ≤ H.boundary a + s.p (-32000704))
    (hb : H.boundary b - s.p (-32000704) < t ∧ t ≤ H.boundary b + s.p (-32000704))
    (h : a.2 = b.2) : a = b := by
  refine Prod.ext (Subtype.ext ?_) h
  by_contra hn
  have hw := s.step_le (show (-32000704 : ℤ) < -31999680 by decide)
  unfold boundary at ha hb
  rw [h] at ha
  split at ha <;> rename_i hh
  · rw [ite_eq_left hh] at hb
    rcases H.intervals.apart _ _ hn with he | he <;>
      linarith only [ha.1,ha.2,hb.1,hb.2,he,H.intervals.wide a.1,H.intervals.wide b.1,
        hw,s.nn (-32000704)]
  · rw [ite_eq_right hh] at hb
    rcases H.intervals.apart _ _ hn with he | he <;>
      linarith only [ha.1,ha.2,hb.1,hb.2,he,H.intervals.wide a.1,H.intervals.wide b.1,
        hw,s.nn (-32000704)]

theorem boundary_overlap [Fintype σ] (H : Current s V Ω σ κ) (t : ℝ) :
    (univ.filter fun e => H.boundary e - s.p (-32000704) < t ∧
      t ≤ H.boundary e + s.p (-32000704)).card ≤ 2 := by
  have hb : (univ : Finset Bool).card = 2 := by simp
  rw [← hb]
  exact card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) (fun _ ha _ hb hh =>
    boundary_unique (mem_filter.mp ha).2 (mem_filter.mp hb).2 hh)

namespace Active

variable [Fintype α] [DecidableEq α] (P : H.Active α)

def individual (x : α) := H.c (P.vertex x)

def retained (x : α) := H.now.q (P.vertex x)

def value (i : P.Index) := H.score (P.mark i)

def low (i : P.Index) := (P.members i).inf' (P.has i) P.individual

def high (i : P.Index) := (P.members i).sup' (P.has i) P.individual

theorem minima (i : P.Index) : ∃ x ∈ P.members i, P.low i = H.c (P.vertex x) :=
  exists_mem_eq_inf' (P.has i) _

theorem maxima (i : P.Index) : ∃ x ∈ P.members i, P.high i = H.c (P.vertex x) :=
  exists_mem_eq_sup' (P.has i) _

theorem contains {i : P.Index} {x : α} (hx : x ∈ P.members i) :
    P.low i ≤ P.individual x ∧ P.individual x ≤ P.high i :=
  ⟨inf'_le _ hx,le_sup' _ hx⟩

theorem ordered (i : P.Index) : P.low i ≤ P.high i :=
  (P.contains (P.inside i)).1.trans (P.contains (P.inside i)).2

theorem lower (i : P.Index) : 0 ≤ P.low i :=
  le_inf' _ _ (fun x _ => (H.trial.range (P.vertex x)).1)

theorem upper (i : P.Index) : P.high i ≤ 1 :=
  sup'_le _ _ (fun x _ => (H.trial.range (P.vertex x)).2)

theorem across (i j : P.Index) (h : P.low j ≤ P.high i) :
    P.high i - P.low j ≤ 8 * (P.value i - P.value j) ∨
    ∃ z : H.Survivor, (i ∈ including P.layout z ∧ i ∉ preceding P.layout z) ∧
      j ∈ including P.layout z ∧ j ∉ preceding P.layout z := by
  obtain ⟨x,hx,he⟩ := P.maxima i
  obtain ⟨y,hy,he'⟩ := P.minima j
  rw [he',he] at h
  rcases H.comparison h with hh | ⟨z,hz,hz'⟩
  · left
    rw [P.member_score hx,P.member_score hy] at hh
    rw [he,he']
    exact hh
  · right
    let t : H.Survivor := ⟨z,(H.tag_eq.mp hz).2⟩
    exact ⟨t,(P.in_slab t i).mpr ((P.member_tag hx).symm.trans hz),
      (P.in_slab t j).mpr ((P.member_tag hy).symm.trans hz')⟩

theorem before_cut (z : H.Survivor) (i : P.Index) :
    (i ∈ preceding P.layout z → H.intervals.hi z + 4 * s.p (-32000704) ≤ P.low i) ∧
    (i ∉ preceding P.layout z → P.high i ≤ H.intervals.hi z - 4 * s.p (-32000704)) := by
  rw [P.start_iff]
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := P.minima i
    rw [he]
    exact (H.cut z.property (P.vertex x)).1 (by rw [P.member_angle hx]; exact h)
  · intro h
    obtain ⟨x,hx,he⟩ := P.maxima i
    rw [he]
    exact (H.cut z.property (P.vertex x)).2.1 (by rw [P.member_angle hx]; exact le_of_not_gt h)

theorem after_cut (z : H.Survivor) (i : P.Index) :
    (i ∈ including P.layout z → H.intervals.lo z + 4 * s.p (-32000704) ≤ P.low i) ∧
    (i ∉ including P.layout z → P.high i ≤ H.intervals.lo z - 4 * s.p (-32000704)) := by
  rw [P.stop_iff]
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := P.minima i
    rw [he]
    exact (H.cut z.property (P.vertex x)).2.2.1 (by rw [P.member_angle hx]; exact h)
  · intro h
    obtain ⟨x,hx,he⟩ := P.maxima i
    rw [he]
    exact (H.cut z.property (P.vertex x)).2.2.2 (by rw [P.member_angle hx]; exact lt_of_not_ge h)

theorem cut_gap (B : Finset P.Index) (b : ℝ)
    (hb : ∀ i, (i ∈ B → b + 4*s.p (-32000704) ≤ P.low i) ∧
      (i ∉ B → P.high i ≤ b - 4*s.p (-32000704)))
    (he : ∀ i j, i ∈ B → j ∉ B → P.angular j < P.angular i) :
    BoundaryGap P.low P.high P.value 8 B := by
  intro i hi j hj
  have h : P.high j < P.low i := by
    linarith only [(hb i).1 hi,(hb j).2 hj,s.positive (-32000704)]
  refine ⟨h,?_⟩
  rcases P.across i j ((P.ordered j).trans (h.le.trans (P.ordered i))) with hh | ⟨z,ha,hu⟩
  · exact hh
  · have ht := he i j hi hj
    unfold angular at ht
    rw [(H.tag_position ((P.in_slab z i).mp ha)).2.1,
      (H.tag_position ((P.in_slab z j).mp hu)).2.1] at ht
    exact (lt_irrefl _ ht).elim

theorem ranges : RangeOrder (preceding P.layout) (including P.layout) P.low P.high
    P.value 8 (fun z => H.intervals.mid z) (fun z => H.intervals.lo z) (fun z => H.intervals.hi z) := by
  refine ⟨?_,?_,P.across,?_,?_⟩
  · intro z
    exact P.cut_gap _ _ (P.before_cut z) (fun i j hi hj =>
      (le_of_not_gt (mt (P.start_iff z j).mpr hj)).trans_lt ((P.start_iff z i).mp hi))
  · intro z
    exact P.cut_gap _ _ (P.after_cut z) (fun i j hi hj =>
      (lt_of_not_ge (mt (P.stop_iff z j).mpr hj)).trans_le ((P.stop_iff z i).mp hi))
  · intro z
    linarith only [H.intervals.wide z,H.intervals.width]
  · intro z i hi hn
    refine ⟨(H.tag_position ((P.in_slab z i).mp ⟨hi,hn⟩)).1,?_,?_⟩
    · linarith only [(P.after_cut z i).1 hi,s.nn (-32000704)]
    · linarith only [(P.before_cut z i).2 hn,s.nn (-32000704)]

theorem start_mem {i : P.Index} {x : α} (hx : x ∈ P.members i) (z : H.Survivor) :
    x ∈ P.layout.start z ↔ i ∈ preceding P.layout z := by
  rw [P.layout_start, P.start_iff, ← (H.sides z.property (P.vertex x)).1,P.member_angle hx]

theorem stop_mem {i : P.Index} {x : α} (hx : x ∈ P.members i) (z : H.Survivor) :
    x ∈ P.layout.start z ∪ P.layout.region z ↔ i ∈ including P.layout z := by
  rw [mem_union,P.start_mem hx,P.layout_region,P.mem_region,P.member_tag hx]
  rw [including,mem_union,List.mem_toFinset]
  exact or_congr Iff.rfl P.in_list.symm

variable [Fintype σ]

theorem guards : Guards P.layout.A P.low P.high (slabEndpoint P.layout) H.boundary
    (s.p (-32000704)) := by
  refine ⟨s.nn _,boundary_start,boundary_stop,H.boundary_overlap,?_,?_⟩
  · rintro ⟨z,(_|_)⟩ i x hx hh
    · have hp := (P.start_mem hx z).mp hh
      change H.intervals.hi z + s.p (-32000704) ≤ _
      linarith only [(P.before_cut z i).1 hp,s.nn (-32000704)]
    · have hp := (P.stop_mem hx z).mp hh
      change H.intervals.lo z + s.p (-32000704) ≤ _
      linarith only [(P.after_cut z i).1 hp,s.nn (-32000704)]
  · rintro ⟨z,(_|_)⟩ i x hx hh
    · have hp := mt (P.start_mem hx z).mpr hh
      change _ ≤ H.intervals.hi z - s.p (-32000704)
      linarith only [(P.before_cut z i).2 hp,s.nn (-32000704)]
    · have hp := mt (P.stop_mem hx z).mpr hh
      change _ ≤ H.intervals.lo z - s.p (-32000704)
      linarith only [(P.after_cut z i).2 hp,s.nn (-32000704)]

end Active
end
end SFM.CenterUpdate.Current

