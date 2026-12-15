module

public import SFM.RestrictionAuditSignedProjection
public import SFM.CenterUpdateFile

/-!
# Exterior routes at a real work file

Only the prior paid receipts are needed. The numerical geometry and
all the row decoders refer to the same posterior and recorded bits.
-/

@[expose] public section
namespace SFM.Prior.Control.Center
open Finset RestrictionAudit LiveProgress PriceTransport
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T d : ℕ} {Ω : Type} [Fintype Ω] {g : Ground n} {s : Budget.Scale}
    {G : Grid s n} {C : Ground n → Type} {π : Input n Ω} {u : Desk T G Ω C}
    {hu : u.positive} {b : ℕ} {E : Epoch g Ω} {f : File s G Ω C g}
    (P : Center π u hu b E f) {M : FiniteMenu.Global n}
    {D : Reset.Design P.anchor.screen.current P.birth.slot n d}
    {Y : D.Plans P.projection.active}

theorem routes (a : Receipts M π.sample u hu E D P.projection.active Y) :
    Register.Routes (u.rows hu) (labelsAt π.sample)
      ((source T Ω (File s G Ω C)).words (labelsAt π.sample) s n T u)
      (trim (u.rows hu) E.keep) s (E.address ∘ P.projection.active.layout.leader)
      (Reset.boosted P.projection.active P.birth.slot (s.p (-14912000)))
      (Boost.radii P.projection.active.angular) := by
  let V := (source T Ω (File s G Ω C)).now u
  have hw : ∀ i, (u.rows hu).p i = V.weight V.time i / ∑ j, V.weight V.time j := by
    rw [show V.weight V.time = u.weight from (source T Ω (File s G Ω C)).now_weight u]
    exact fun _ => rfl
  obtain ⟨i,hi⟩ := a.registered
  have h := E.allRows (u.rows hu) (target π) D.size a.time V.weight V.fresh hw
    ⟨i,fun j _ => hi j⟩ P.admitted a.stable
  have hm : Register.Matches P.anchor.screen.current.now (u.rows hu)
      (bits (target π)) E.keep g.origin :=
    ⟨g.origin_injective,fun _ => rfl,rfl,rfl⟩
  exact Register.projected P.projection hm h

end
end SFM.Prior.Control.Center
