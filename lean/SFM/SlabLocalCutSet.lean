module

public import SFM.SlabLocalCenter
public import SFM.RestrictionAuditThresholds

/-!
# Physical cuts for a changing live quotient

The endpoints of surviving slabs were paid at birth. The remaining
addresses in the complete list are all cuts of the rounded center.
Strict interiority of every active atom identifies the empty cut with
the upper threshold and rules out a separate zero threshold. The
persistent record refers only to the saved watch on the birth labels.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget RestrictionAudit
open CenterUpdate.Host.Epoch (Projection mesh)
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T b : ℕ} {ι : Type} [Fintype ι] {s : Scale} {G : Grid s n}
    {C : Ground n → Type} {g : Ground n}
    {π : Input n ι} {u v : Desk T G ι C} {M : FiniteMenu.Global n}
    {E : Epoch g ι} {f d : File s G ι C g} {hu : u.positive}

def cutLayout (p : Fin g.size → ℕ) : Repair.Layout (Fin g.size) Unit := ⟨p,fun _ => ()⟩

def cutSet (s : Scale) (g : Ground n) (p : Fin g.size → ℕ) :=
  Repair.cuts (expand g.labels ∅) (Projection.blocks g.labels) (Repair.Dyadic.size (mesh s))
    (cutLayout (g := g) p)

theorem cutSet_eq {K : Type} (s : Scale) (g : Ground n) (p : Fin g.size → ℕ)
    (x : Repair.Layout (Fin g.size) K) (hx : x.pos = p) :
    cutSet s g p =
      Repair.cuts (expand g.labels ∅) (Projection.blocks g.labels) (Repair.Dyadic.size (mesh s)) x := by
  subst p
  rfl

def File.CutsPaid (f : File s G ι C g) (π : Input n ι) (b : ℕ) (u : Desk T G ι C) :=
  ∀ W, f.registers.watch = some W → ∀ hw : W.Good (target π) b,
    cutSet s g (W.initial (target π) b hw).position ⊆ u.paid.toFinset

theorem File.CutsPaid.empty (h : f.registers.watch = none) : f.CutsPaid π b u :=
  fun _ he => by cases h.symm.trans he

theorem File.CutsPaid.transfer (h : f.CutsPaid π b u)
    (hw : d.registers.watch = f.registers.watch) (hp : u.paid ⊆ v.paid) :
    d.CutsPaid π b v :=
  fun W he hg _ hq => List.mem_toFinset.mpr
    (hp (List.mem_toFinset.mp (h W (hw.symm.trans he) hg hq)))

namespace Center
variable (P : Center π u hu b E f)

def cuts := cutSet s g P.anchor.screen.position

theorem cuts_eq {K : Type} (x : Repair.Layout (Fin g.size) K)
    (hx : x.pos = P.anchor.screen.position) :
    P.cuts = Repair.cuts (expand g.labels ∅) (Projection.blocks g.labels)
      (Repair.Dyadic.size (mesh s)) x := cutSet_eq s g _ x hx

theorem positions (i : P.projection.active.Index) :
    0 < P.projection.active.layout.q i ∧ P.projection.active.layout.q i < 1 := by
  have hh := (s.positive _).trans_le (P.projection.active.radius_floor i)
  unfold CenterUpdate.radius at hh
  have hm := (div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 16)).mp hh
  exact ⟨hm.trans_le (min_le_left _ _),sub_pos.mp (hm.trans_le (min_le_right _ _))⟩

theorem paid_thresholds (hp : P.cuts ⊆ u.paid.toFinset) : P.Thresholds :=
  P.thresholds (cutLayout (g := g) P.anchor.screen.position) rfl hp

theorem complete_paid (h : f.Certified M π b u) (hp : P.cuts ⊆ u.paid.toFinset) :
    ∀ U ∈ complete P.projection.active.layout E.restriction.labels, U ∈ u.paid := by
  intro U hu'
  rcases mem_union.mp hu' with hU|hU
  · rcases mem_union.mp hU with hU|hU
    · rcases mem_insert.mp hU with rfl|hU
      · have he := P.paid_thresholds hp 1 (mem_insert_self _ _)
        have he' : P.projection.active.layout.cut 1 = ∅ := by
          have hq (i) : ¬ 1 ≤ P.projection.active.layout.q i := (P.positions i).2.not_ge
          simp [Slab.Layout.cut,hq,Interleave.cover]
        rw [he'] at he
        exact he
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hU
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact P.paid_thresholds hp _ (mem_insert_of_mem
        (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),(P.positions i).1⟩))
    obtain ⟨z,_,rfl⟩ := mem_image.mp hU
    exact (P.projection.corners g.labels).start z ▸
      (h.paid.endpoints (Projection.back P.anchor.screen z)).1
  obtain ⟨z,_,rfl⟩ := mem_image.mp hU
  exact (P.projection.corners g.labels).finish z ▸
    (h.paid.endpoints (Projection.back P.anchor.screen z)).2

end Center
end
end SFM.Prior.Control
