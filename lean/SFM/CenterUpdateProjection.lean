module

public import SFM.CenterUpdateBirth
public import SFM.RestrictionAuditPadding

/-!
# Reconstructing every partial-slab address on the birth ground

A temporary quotient may select any representative of each surviving
class. Each label agrees in membership with its representative, and
the only nontrivial classes have been marked. A surviving slab therefore
contains every one of its original labels as a singleton class. Even the
labels outside the slab that have since become pins keep their side of
each of its boundaries.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch
open Finset Budget RestrictionAudit
open scoped Classical
noncomputable section

variable {L Ω : Type*} [Fintype L] [Fintype Ω] {s : Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m}

structure Projection (W : E.Watch R T Z) (g : Ground m) : Prop where
  naming : E.Standard
  same : ∀ i, T.visit.raw i (g.leader i) = 0
  separate : g.Separated T.visit.raw (s.p (-32000064))
  single : ∀ i ∉ Z, i ≠ E.B.lo → i ≠ E.B.hi → ∀ j, T.visit.raw i j = 0 → j = i

namespace Projection
variable (J : Projection W g)

def back (W : E.Watch R T Z) : W.current.Survivor ↪ E.initial.Survivor where
  toFun z := ⟨z.val,E.all_safe z.val⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun z : E.initial.Survivor => z.val) h)

include J in
theorem live (x : Fin g.size) : W.current.live (.inr (g.rep x)) := by
  have hl := J.separate (.inr x) (.inl false) (by simp)
  have hu := J.separate (.inr x) (.inl true) (by simp)
  have hops : T.visit.Ends (.inl false) (.inl true) := by
    rw [← J.naming.low,← J.naming.high]
    exact T.ends
  change s.p (-32000064) ≤ T.visit.raw (.inr (g.rep x)) (.inl false) at hl
  change s.p (-32000064) ≤ T.visit.raw (.inr (g.rep x)) (.inl true) at hu
  rw [(hops.retained_edges _).1] at hl
  rw [(hops.retained_edges _).2] at hu
  change 0 < T.visit.q (.inr (g.rep x)) ∧ T.visit.q (.inr (g.rep x)) < 1
  constructor <;> linarith only [hl,hu,s.positive (-32000064)]

def active : W.current.Active (Fin g.size) where
  vertex i := .inr (g.rep i)
  live := J.live
  apart i j h := ((s.positive _).trans_le (J.separate (.inr i) (.inr j) (mt Sum.inr.inj h))).ne'

def old := J.naming.birth

include J

theorem fixed_bits : E.first.p (.inl false) = 0 ∧ E.first.p (.inl true) = 1 := by
  rw [← J.naming.low,← J.naming.high]
  exact E.endpoints.ordinary

theorem same_angle (i : Fin m) :
    W.current.q (.inr i) = W.current.q (g.origin (g.labels i)) := by
  have he : W.current.now.raw (.inr i) (g.origin (g.labels i)) = 0 := J.same (.inr i)
  have hc := W.current.identified he
  have ht : W.current.tag (.inr i) = W.current.tag (g.origin (g.labels i)) := by
    by_cases hh : g.origin (g.labels i) = .inr i
    · rw [hh]
    have left : W.current.tag (.inr i) = none := by
      by_contra hn
      exact hh (J.single _ (W.current.tag_free hn) (by rw [J.naming.low];simp)
        (by rw [J.naming.high];simp) _ he)
    have right : W.current.tag (g.origin (g.labels i)) = none := by
      by_contra hn
      have hb := W.current.live_treated hn
      have h₁ : g.origin (g.labels i) ≠ E.B.lo := fun eq =>
        (W.current.interior hb).1 (eq ▸ E.endpoints.ordinary.1)
      have h₂ : g.origin (g.labels i) ≠ E.B.hi := fun eq =>
        (W.current.interior hb).2 (eq ▸ E.endpoints.ordinary.2)
      exact hh (J.single _ (W.current.tag_free hn) h₁ h₂ _
        ((T.visit.raw_pseudo.symm _ _).trans he)).symm
    exact left.trans right.symm
  exact congrArg W.current.rounding.toReal
    (show W.current.score (.inr i) = W.current.score (g.origin (g.labels i)) by
      change (W.current.tag (.inr i)).elim (W.current.c _) _ =
        (W.current.tag (g.origin (g.labels i))).elim (W.current.c _) _
      rw [hc,ht])

theorem selected_start (z : W.current.Survivor) (v : Index g.size) :
    selected (J.active.layout.start z) v ↔
      E.line.intervals.hi z.val < E.first.p (g.origin v) := by
  rcases v with (_|i)
  · rename_i b
    cases b
    · change false = true ↔ _ < E.first.p (.inl false)
      rw [J.fixed_bits.1]
      have hl : 0 ≤ E.line.intervals.hi z.val := by
        linarith only [E.line.intervals.lower z.val,E.line.intervals.wide z.val,
          E.line.intervals.width]
      simp [not_lt_of_ge hl]
    · change true = true ↔ _ < E.first.p (.inl true)
      rw [J.fixed_bits.2]
      have hl : E.line.intervals.hi z.val < 1 := by
        linarith only [E.line.intervals.upper z.val,E.line.intervals.width]
      simp [hl]
  · exact J.active.layout_start z i

theorem expand_start (z : W.current.Survivor) :
    expand g.labels (J.active.layout.start z) = J.old.layout.start (back W z) := by
  ext i
  rw [mem_expand,J.selected_start,J.old.layout_start]
  change W.current.intervals.hi z.val < W.current.birth.p (g.origin (g.labels i)) ↔
    W.current.intervals.hi z.val < W.current.birth.p (.inr i)
  rw [← (W.current.sides z.property _).1,← (W.current.sides z.property _).1,J.same_angle i]

theorem in_old (z : W.current.Survivor) (i : Fin m) :
    i ∈ J.old.layout.region (back W z) ↔ W.current.tag (.inr i) = some z.val := by
  rw [J.old.layout_region,J.old.mem_region,E.initial.tag_eq,W.current.tag_eq]
  exact ⟨fun h => ⟨h.1,z.property⟩,fun h => ⟨h.1,E.all_safe _⟩⟩

theorem in_current (z : W.current.Survivor) (i : Fin g.size) :
    i ∈ J.active.layout.region z ↔ W.current.tag (.inr (g.rep i)) = some z.val := by
  rw [J.active.layout_region,J.active.mem_region]
  rfl

theorem one {z : W.current.Survivor} {i : Fin m} (hi : i ∈ J.old.layout.region (back W z))
    {j : Index m} (hj : T.visit.raw (.inr i) j = 0) : j = .inr i :=
  J.single _ (W.current.tag_free (Option.ne_none_iff_exists'.mpr ⟨_,(J.in_old z i).mp hi⟩))
    (by rw [J.naming.low];simp) (by rw [J.naming.high];simp) _ hj

theorem region (z : W.current.Survivor) :
    (J.active.layout.region z).image g.rep = J.old.layout.region (back W z) := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (J.in_old z _).mpr ((J.in_current z _).mp hj)
  · intro hi
    have he : g.origin (g.labels i) = .inr i := J.one hi (J.same (.inr i))
    cases hl : g.labels i with
    | inl b => rw [hl] at he; cases he
    | inr j =>
      rw [hl] at he
      have hg : g.rep j = i := Sum.inr.inj he
      exact mem_image.mpr ⟨j,(J.in_current z _).mpr (hg.symm ▸ (J.in_old z _).mp hi),hg⟩

theorem expand_partial (z : W.current.Survivor) (S : Finset (Fin g.size))
    (hs : S ⊆ J.active.layout.region z) :
    expand g.labels (J.active.layout.start z ∪ S) =
      J.old.layout.start (back W z) ∪ S.image g.rep := by
  rw [← J.expand_start z]
  ext i
  rw [mem_union,mem_expand,mem_expand]
  constructor
  · intro h
    cases he : g.labels i with
    | inl b =>
      rw [he] at h
      exact Or.inl h
    | inr j =>
      rw [he] at h
      rcases mem_union.mp h with ha | hb
      · exact Or.inl ha
      · have hj := (J.in_old z _).mpr ((J.in_current z j).mp (hs hb))
        have hr : T.visit.raw (.inr i) (.inr (g.rep j)) = 0 := by
          have hh : T.visit.raw (.inr i) (g.origin (g.labels i)) = 0 := J.same _
          rw [he] at hh
          exact hh
        have hh := J.one hj ((T.visit.raw_pseudo.symm _ _).trans hr)
        exact Or.inr (mem_image.mpr ⟨j,hb,(Sum.inr.inj hh).symm⟩)
  · rintro (ha | hb)
    · cases he : g.labels i with
      | inl b => rw [he] at ha; exact ha
      | inr j => rw [he] at ha; exact mem_union.mpr (Or.inl ha)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    rw [g.valid]
    exact mem_union.mpr (Or.inr hj)

end Projection
end
end SFM.CenterUpdate.Host.Epoch
