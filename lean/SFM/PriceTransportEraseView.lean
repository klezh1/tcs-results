module
public import SFM.PriceTransportErasePortable
public import SFM.CenterUpdateSliceGuard
public import SFM.FiniteMenuRecurrent

/-! # Retaining a sparse window through a quiet visit -/

@[expose] public section
namespace SFM.Prior.Control.MemoryAt.View
open Finset RestrictionAudit InformationCost LiveProgress
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (Projection mesh)
open LiveProgress.Reset.Projection
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale} {G : Grid s n}
    {g : Ground n} {π : Input n ι} {b : ℕ}
    {A W A' W' : MemoryAt s G ι g} (P : View (target π) b A W) (Q : View (target π) b A' W')
    (he : A.base.μ = A'.base.μ) (h : Large s n)
    {M : FiniteMenu.Global n} {paid : List (SetAt n)} {rows : Finset ι}

theorem earlier_strips (hp : P.stripsPaid paid rows h M) :
    ∀ j i w, PortableStrip (P.project Q he) (P.resident Q he h) M
      (fun k => (π.sample k).val) g.labels paid rows h g.size_le P.birth.card j i w :=
  (P.reduce Q he h (fun J D => ∀ j i w, PortableStrip J D M
    (fun k => (π.sample k).val) g.labels paid rows h g.size_le P.birth.card j i w)).mp hp

theorem no_piece (j : Reset.Design.Entries (Index g.size) (Position G g) n)
    (i : (P.design h).Groups j) (w : Sparse.Parity.Rows (n^2))
    (hz : A.piece (target π) b j.1 = ∅) :
    PortableStrip P.projection (P.design h) M (fun o => (π.sample o).val)
      g.labels paid rows h g.size_le P.birth.card j i w := by
  apply PortableStrip.inactive
  rintro ⟨x,hx⟩
  have ho : Reset.lift P.projection.active x ∈ (P.screen.current.G.outside j.1)ᶜ :=
    mem_compl.mpr (mem_filter.mp (mem_filter.mp hx).1).2
  rw [P.active j.1,hz] at ho
  exact notMem_empty _ ho

theorem quiet_strips (Q : View (target π) b A' W)
    (hg : A'.E.live = A.E.live ∨ A'.E.live.size < A.E.live.size)
    (hl : ∀ v : Position G g, G.radius v.1 ≤ s.p (-960000) →
      A'.piece (target π) b v = A.piece (target π) b v ∨ A'.piece (target π) b v = ∅)
    (hp : P.stripsPaid paid rows h M) :
    Q.stripsPaid paid rows h M := by
  intro j i' w
  by_cases hz : A'.piece (target π) b j.1 = ∅
  · exact Q.no_piece h j i' w hz
  have hs : G.radius j.1.1 ≤ s.p (-960000) →
      A.piece (target π) b j.1 = A'.piece (target π) b j.1 :=
    fun hlow => ((hl j.1 hlow).resolve_right hz).symm
  let eqn := P.same_birth Q
  obtain ⟨i,p,guard⟩ := P.quiet_guard eqn h j w Q i' hg hs
  intro J' _ D' i'' e hguard
  exact P.earlier_strips Q eqn h hp j i w J' D' i'' (p.trans e)
    (SameStrip.guard_trans guard hguard)

end
end SFM.Prior.Control.MemoryAt.View
