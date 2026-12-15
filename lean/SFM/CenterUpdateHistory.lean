module

public import SFM.CenterUpdateAnchor
public import SFM.CenterUpdateMotion

/-!
# The installed cuts of the previous watch

The memory stores the row of the last installation. Its marks are
exactly the still persistent marks before a new visit. Relabelling that
row with today's birth certificate leaves the installed physical
coordinates unchanged. This supplies the old endpoint of the repaired
movement trace from the register invariant alone.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement Resample RestrictionAudit
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n : ℕ} {ι K : Type} [Fintype ι] {g : Ground n} {s : Scale} {D : Grid s n}

namespace MemoryAt
variable (A : MemoryAt s D ι g) (X : ι → SetAt n) (b : ℕ)
    (W : MemoryAt s D ι g) (ha : A.Good X b) (hw : W.Good X b)
    (he : W.base.μ = A.base.μ)

theorem replay :
    (A.base.epoch X b ha.opened).Watch (A.asRow X b W ha hw he)
      (A.asRow X b W ha hw he) (W.next X b hw).old := by
  rcases A with ⟨⟨μ,_,_,_⟩,_,_,_⟩
  rcases W with ⟨⟨μ',_,_,_⟩,_,_,_⟩
  change μ' = μ at he
  subst μ'
  exact initial _ _ _ hw

theorem replay_position :
    (A.replay X b W ha hw he).position = (W.initial X b hw).position := by
  rcases A with ⟨⟨μ,_,_,_⟩,_,_,_⟩
  rcases W with ⟨⟨μ',_,_,_⟩,_,_,_⟩
  change μ' = μ at he
  subst μ'
  rfl

theorem advance (hm : W.marks X b = A.base.old) :
    (W.next X b hw).old ⊆ (A.next X b ha).old := by
  have hl : (Sum.inl false : Index g.size) ∉ (W.next X b hw).old :=
    (W.initial X b hw).low
  have hh : (Sum.inl true : Index g.size) ∉ (W.next X b hw).old :=
    (W.initial X b hw).high
  rw [← W.marks_eq X b hw,hm] at hl hh ⊢
  exact ((A.row X b ha).host A.base.sheet).persists _ _ hl hh

end MemoryAt

namespace Registers.Anchor
variable {R : Registers s D ι g} {X : ι → SetAt n} {b t : ℕ} {ν : Law ι} {E : Epoch g ι}
    {ha : (R.visit t ν E).Good X b}
    (P : R.Anchor X b t ν E ha) (h : R.Ready X b t)
    {W : MemoryAt s D ι g} (hw : R.watch = some W)

theorem prior :
    (R.frozen.epoch X b ha.opened).Watch
      ((R.visit t ν E).asRow X b W ha (h.previous W hw).1 (h.previous W hw).2.1)
      ((R.visit t ν E).asRow X b W ha (h.previous W hw).1 (h.previous W hw).2.1)
      (W.next X b (h.previous W hw).1).old :=
  (R.visit t ν E).replay X b W ha (h.previous W hw).1 (h.previous W hw).2.1

theorem off {i : Fin g.size} (hi : i ∉ P.screen.moved) :
    (prior (ha := ha) h hw).position i = P.screen.position i ∧
      (prior (ha := ha) h hw).current.tag (.inr i) = P.screen.current.tag (.inr i) ∧
      (prior (ha := ha) h hw).current.c (.inr i) = P.screen.current.c (.inr i) ∧
      (.inr i : Index g.size) ∉ ((R.visit t ν E).next X b ha).old :=
  (prior (ha := ha) h hw).unexposed P.screen
    ((R.visit t ν E).advance X b W ha (h.previous W hw).1 (h.previous W hw).2.2.2) hi

theorem motion {x y : Repair.Layout (Fin g.size) K}
    (hx : x.pos = (W.initial X b (h.previous W hw).1).position)
    (hy : y.pos = P.screen.position)
    (he : ∀ i ∉ P.screen.moved, x.key i = y.key i) {a b₀ c d : ℕ} :
    ∃ l r, Repair.Program.Motion
      ⟨P.screen.moved.card,((R.visit t ν E).next X b ha).old.card,
        Repair.jumpCap s,a,b₀,c,d⟩ x y P.screen.moved ((R.visit t ν E).next X b ha).old l r :=
  (prior (ha := ha) h hw).motion P.screen
    ((R.visit t ν E).advance X b W ha (h.previous W hw).1 (h.previous W hw).2.2.2)
    (hx.trans ((R.visit t ν E).replay_position X b W ha
      (h.previous W hw).1 (h.previous W hw).2.1).symm) hy he

theorem quiet_position (hr : ¬R.reset X b t ν E) :
    P.screen.position = (P.old.initial X b (h.previous _ (P.quiet hr)).1).position :=
  P.position

end Registers.Anchor
end
end SFM.Prior.Control
