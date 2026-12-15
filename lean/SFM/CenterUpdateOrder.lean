module

public import SFM.CenterUpdateQuotient

/-!
# The comparison order and its boundary clearances

Every surviving slab contributes a single angular tie block. The
prefixes on either side are expressed as sets of the original labels
by testing the birth positions against the original boundaries.
The comparison scores retain the unrounded midpoints.
-/

@[expose] public section
namespace SFM.CenterUpdate.Current
open Finset Budget
open scoped Classical
noncomputable section

variable {V Ω σ κ : Type*} [Fintype V] [Fintype Ω] [Fintype κ] {s : Scale}
    (H : Current s V Ω σ κ) {i j : V} {z : σ}

def safe := H.intervals.safe H.marks (s.p (-31360000))

def center (z : σ) := H.rounding.toReal (H.intervals.mid z)

theorem tag_eq : H.tag i = some z ↔ H.intervals.inside z i ∧ H.safe z :=
  H.intervals.tag_some

theorem tag_position (ht : H.tag i = some z) :
    H.score i = H.intervals.mid z ∧ H.q i = H.center z ∧
    H.intervals.lo z + 4 * s.p (-32000704) ≤ H.c i ∧
    H.c i ≤ H.intervals.hi z - 4 * s.p (-32000704) := by
  have hh := H.tag_eq.mp ht
  have hs : H.score i = H.intervals.mid z := H.intervals.score_some hh
  refine ⟨hs,congrArg H.rounding.toReal hs,?_⟩
  rw [H.trial.fixed _ (H.tag_free (show H.treated i by rw [treated,ht];simp))]
  exact H.intervals.inside_clear hh.1

theorem tag_none (hi : ¬ H.treated i) : H.score i = H.c i :=
  H.intervals.score_none (not_ne_iff.mp hi)

theorem score_near (i : V) : |H.score i - H.c i| ≤ s.p (-31999680) :=
  H.intervals.score_near (s.nn _) H.trial i

theorem center_rounded (z : σ) : |H.center z - H.intervals.mid z| ≤ s.p (-32000383) := by
  obtain ⟨hl,hu⟩ := H.intervals.mid_inside z
  exact H.rounding.close _ (by linarith only [hl,H.intervals.lower z,H.intervals.width])
    (by linarith only [hu,H.intervals.upper z,H.intervals.width])

theorem above (hz : H.safe z) (hi : H.intervals.hi z < H.birth.p i) :
    H.intervals.hi z + 4 * s.p (-32000704) ≤ H.c i ∧
    H.intervals.hi z ≤ H.score i ∧ H.center z < H.q i := by
  have hc := (H.intervals.boundary (s.mono (by decide)) H.trial hz i).2.1 hi
  have hs : H.intervals.hi z ≤ H.score i := by
    cases ht : H.tag i with
    | none =>
      rw [H.tag_none (show ¬ H.treated i from not_not.mpr ht)]
      linarith only [hc,s.nn (-32000704)]
    | some t =>
      have hb := (H.tag_eq.mp ht).1
      have hn : z ≠ t := by rintro rfl; exact not_lt_of_ge hb.2 hi
      have hh := (H.intervals.apart z t hn).resolve_right
        (fun h => by linarith only [h,hb.2,hi,H.intervals.wide z,H.intervals.width])
      rw [(H.tag_position ht).1]
      linarith only [hh,(H.intervals.mid_inside t).1,H.intervals.width]
  refine ⟨hc,hs,?_⟩
  linarith only [(abs_sub_le_iff.mp (H.rounded i)).2,
    (abs_sub_le_iff.mp (H.center_rounded z)).1, (H.intervals.mid_inside z).2,hs,
    s.positive (-32000383),s.step_le (show (-32000383 : ℤ) < -31999680 by decide)]

theorem below (hz : H.safe z) (hi : H.birth.p i < H.intervals.lo z) :
    H.c i ≤ H.intervals.lo z - 4 * s.p (-32000704) ∧
    H.score i ≤ H.intervals.lo z ∧ H.q i < H.center z := by
  have hc := (H.intervals.boundary (s.mono (by decide)) H.trial hz i).1 hi
  have hs : H.score i ≤ H.intervals.lo z := by
    cases ht : H.tag i with
    | none =>
      rw [H.tag_none (show ¬ H.treated i from not_not.mpr ht)]
      linarith only [hc,s.nn (-32000704)]
    | some t =>
      have hb := (H.tag_eq.mp ht).1
      have hn : z ≠ t := by rintro rfl; exact not_lt_of_ge hb.1 hi
      have hh := (H.intervals.apart z t hn).resolve_left
        (fun h => by linarith only [h,hb.1,hi,H.intervals.wide z,H.intervals.width])
      rw [(H.tag_position ht).1]
      linarith only [hh,(H.intervals.mid_inside t).2,H.intervals.width]
  refine ⟨hc,hs,?_⟩
  linarith only [(abs_sub_le_iff.mp (H.rounded i)).1,
    (abs_sub_le_iff.mp (H.center_rounded z)).2,(H.intervals.mid_inside z).1,hs,
    s.positive (-32000383),s.step_le (show (-32000383 : ℤ) < -31999680 by decide)]

/-- Rounded ordering at a surviving midpoint is equivalent to an
unrounded comparison at each birth boundary. -/
theorem sides (hz : H.safe z) (i : V) :
    (H.center z < H.q i ↔ H.intervals.hi z < H.birth.p i) ∧
    (H.q i < H.center z ↔ H.birth.p i < H.intervals.lo z) ∧
    (H.q i = H.center z ↔ H.tag i = some z) := by
  rcases lt_or_ge (H.birth.p i) (H.intervals.lo z) with hl | hl
  · have hh := (H.below hz hl).2.2
    have hn : ¬ H.intervals.hi z < H.birth.p i := by
      linarith only [hl,H.intervals.wide z,H.intervals.width]
    have hn' : H.tag i ≠ some z := fun h => hh.ne (H.tag_position h).2.1
    simp [hh,hh.ne,hn,hn',not_lt_of_ge hh.le,hl]
  rcases lt_or_ge (H.intervals.hi z) (H.birth.p i) with hu | hu
  · have hh := (H.above hz hu).2.2
    have hn' : H.tag i ≠ some z := fun h => hh.ne' (H.tag_position h).2.1
    simp [hh,hh.ne',hn',not_lt_of_ge hh.le,hu,not_lt_of_ge hl]
  have ht := H.tag_eq.mpr (show H.intervals.inside z i ∧ H.safe z from ⟨⟨hl,hu⟩,hz⟩)
  simp [(H.tag_position ht).2.1,ht,not_lt_of_ge hl,not_lt_of_ge hu]

theorem cut (hz : H.safe z) (i : V) :
    (H.center z < H.q i → H.intervals.hi z + 4*s.p (-32000704) ≤ H.c i) ∧
    (H.q i ≤ H.center z → H.c i ≤ H.intervals.hi z - 4*s.p (-32000704)) ∧
    (H.center z ≤ H.q i → H.intervals.lo z + 4*s.p (-32000704) ≤ H.c i) ∧
    (H.q i < H.center z → H.c i ≤ H.intervals.lo z - 4*s.p (-32000704)) := by
  obtain ⟨ha,hb,ht⟩ := H.sides hz i
  refine ⟨fun h => (H.above hz (ha.mp h)).1,?_,?_,fun h => (H.below hz (hb.mp h)).1⟩
  · intro h
    rcases h.eq_or_lt with he | hl
    · exact (H.tag_position (ht.mp he)).2.2.2
    · linarith only [(H.below hz (hb.mp hl)).1,H.intervals.wide z,H.intervals.width]
  · intro h
    rcases h.eq_or_lt with he | hl
    · exact (H.tag_position (ht.mp he.symm)).2.2.1
    · linarith only [(H.above hz (ha.mp hl)).1,H.intervals.wide z,H.intervals.width]

theorem gap (ht : H.treated i ∨ H.treated j) (h : H.q j < H.q i) :
    H.c j + 4*s.p (-32000704) ≤ H.c i := by
  rcases ht with hi | hj
  · obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hi
    rw [(H.tag_position hz).2.1] at h
    linarith only [(H.cut (H.tag_eq.mp hz).2 j).2.2.2 h,(H.tag_position hz).2.2.1,s.nn (-32000704)]
  · obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hj
    rw [(H.tag_position hz).2.1] at h
    linarith only [(H.cut (H.tag_eq.mp hz).2 i).1 h,(H.tag_position hz).2.2.2,s.nn (-32000704)]

theorem comparison (h : H.c j ≤ H.c i) :
    H.c i - H.c j ≤ 8 * (H.score i - H.score j) ∨
      ∃ z, H.tag i = some z ∧ H.tag j = some z := by
  by_cases he : ∃ z, H.tag i = some z ∧ H.tag j = some z
  · exact Or.inr he
  left
  have aux (hs : 3 * s.p (-31999680)/8 ≤ H.score i - H.score j) :
      H.c i - H.c j ≤ 8 * (H.score i - H.score j) := by
    linarith only [hs,(abs_sub_le_iff.mp (H.score_near i)).2,
      (abs_sub_le_iff.mp (H.score_near j)).1,s.nn (-31999680)]
  by_cases hi : H.treated i
  · obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hi
    have ha := (H.tag_eq.mp hz).2
    have hh : H.q j < H.center z := by
      rcases lt_trichotomy (H.q j) (H.center z) with hh | hh | hh
      · exact hh
      · exact (he ⟨_,hz,(H.sides ha j).2.2.mp hh⟩).elim
      · linarith only [(H.cut ha j).1 hh,(H.tag_position hz).2.2.2,h,s.positive (-32000704)]
    apply aux
    rw [(H.tag_position hz).1]
    linarith only [(H.below ha ((H.sides ha j).2.1.mp hh)).2.1,(H.intervals.mid_inside z).1]
  by_cases hj : H.treated j
  · obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hj
    have ha := (H.tag_eq.mp hz).2
    have hh : H.center z < H.q i := by
      rcases lt_trichotomy (H.center z) (H.q i) with hh | hh | hh
      · exact hh
      · exact (he ⟨_,(H.sides ha i).2.2.mp hh.symm,hz⟩).elim
      · linarith only [(H.cut ha i).2.2.2 hh,(H.tag_position hz).2.2.1,h,s.positive (-32000704)]
    apply aux
    rw [(H.tag_position hz).1]
    linarith only [(H.above ha ((H.sides ha i).1.mp hh)).2.1,(H.intervals.mid_inside z).2]
  rw [H.tag_none hi,H.tag_none hj]
  linarith only [h]

end
end SFM.CenterUpdate.Current

