module
public import SFM.FilterPrimaryPanel
public import SFM.CenterUpdateNested
public import SFM.FrozenBankDirty

/-!
# Moving a reusable primary receipt between public snapshots

The shared birth law first places both projections in the same epoch.
On a reset, only cells reached by a moved coordinate may need another
measurement. A quiet visit leaves every primary comparison available.
-/

@[expose] public section
namespace SFM.Prior.Control.MemoryAt.View
open Finset RestrictionAudit InformationCost LiveProgress
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (Projection mesh)
open LiveProgress.Reset.Projection
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale} {G : Grid s n}
    {g : Ground n} {X : ι → SetAt n} {b : ℕ}
    {A W A' W' : MemoryAt s G ι g} (P : View X b A W) (Q : View X b A' W')
    (he : A.base.μ = A'.base.μ) (h : Large s n)
    {M : FiniteMenu.Global n} {f : ι → SetAt n → ℝ}
    {paid : List (SetAt n)} {rows : Finset ι} {w : FilterMesh.Window (Index g.size) (mesh s)}

theorem portable_at
    (hp : PortablePrimary P.projection (P.design h) M f g.labels paid rows w) :
    PortablePrimary (P.project Q he) (P.resident Q he h) M f g.labels paid rows w :=
  (P.reduce Q he h (fun J D => PortablePrimary J D M f g.labels paid rows w)).mp hp

include he in
theorem reset_primary (hz : A.marks X b = A'.base.old)
    (hp : PortablePrimary P.projection (P.design h) M f g.labels paid rows w)
    (hw : ¬ dirty Q.projection w) :
    PortablePrimary Q.projection (Q.design h) M f g.labels paid rows w := by
  obtain ⟨same,adm⟩ := reuse_primary (P.project Q he) Q.projection
    (P.resident Q he h) (Q.design h) w (P.advance Q hz) (P.common Q he h) hw
  intro _ _ _ _ _ J' _ D' hj hd
  exact PortablePrimary.move (P.portable_at Q he h hp) same adm J' D' hj hd

theorem quiet_primary (Q : View X b A' W)
    (hg : A'.E.live = A.E.live ∨ A'.E.live.size < A.E.live.size)
    (hp : PortablePrimary P.projection (P.design h) M f g.labels paid rows w) :
    PortablePrimary Q.projection (Q.design h) M f g.labels paid rows w := by
  let he := P.same_birth Q
  obtain ⟨same,adm⟩ := reuse_quiet (P.project Q he) (P.resident Q he h) w
    Q.projection (Q.design h) (P.same_marks Q) (P.same_position Q he)
    (P.same_live Q hg) (P.same_bank Q he h) (P.same_auxiliary Q he h)
  intro _ _ _ _ _ J' _ D' hj hd
  exact PortablePrimary.move (P.portable_at Q he h hp) same adm J' D' hj hd

end
end SFM.Prior.Control.MemoryAt.View
