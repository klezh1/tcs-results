module

public import SFM.RestrictionAuditSignedMap
public import SFM.CenterUpdateExterior
public import SFM.PriceTransportDummy

/-!
# Direct and dummy routes for the active measurement

An actual projection supplies the numerical regimes. Rows are decoded
before the experiment, including ordinary rows outside the retained law.
-/

@[expose] public section
namespace SFM.PriceTransport.Register
open Finset InformationCost LiveProgress LiveProgress.Reset RestrictionAudit CenterUpdate
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale}
    {n T t : ℕ} {g : Ground n} {E : Epoch g Ω}
    {F : Host.Epoch s n (Index g.size) L Ω} {R S : F.Row} {Z : Finset (Index g.size)}
    {W : F.Watch R S Z} (J : Host.Epoch.Projection W E.live)
    {μ : Resample.Law Ω} {X : Ω → Finset (Fin n)}
    {ω : ℕ → Ω → ℝ} {erase : ℕ → Ω → Prop}
    (A : Matches W.current.now μ (bits X) E.keep g.origin)
    (h : RelativeGain.Rows.Check s n T t μ (bits X) ω erase (trim μ E.keep) E.restriction.origin)

include A h in
theorem projected :
    Routes μ (bits X) (rowRecords (bits X) ω erase s n T t) (trim μ E.keep) s
      (E.address ∘ J.active.layout.leader) (boosted J.active F.slot (s.p (-14912000)))
      (Boost.radii J.active.angular) := by
  have he (i : J.active.Index) :
      E.restriction.origin (.inr (J.active.layout.leader i)) = g.origin (J.active.mark i) :=
    g.refine_origin E.live _
  constructor
  · intro i j
    exact A.link h _ _ _ _ (he i) (he j) ((boost_floor J.active _ _).nn i j)
      (LiveProgress.Reset.Projection.exterior J i j le_rfl)
  · intro i
    obtain ⟨b,va,vb⟩ := J.active.dummy_both i
    let y := if b then W.current.hi else W.current.lo
    have hb : E.restriction.origin (.inl b) = g.origin y := by
      change g.origin (.inl b) = g.origin (if b then F.B.hi else F.B.lo)
      rw [J.naming.high,J.naming.low]
      cases b <;> rfl
    refine ⟨E.restriction.origin (.inl b),⟨b,rfl⟩,?_,?_⟩
    · exact A.link h _ _ _ _ (he i) hb (J.active.radius_nonneg i) (.inl va)
    · exact A.link h _ _ _ _ hb (he i) (J.active.radius_nonneg i) (.inl vb)

end
end SFM.PriceTransport.Register
