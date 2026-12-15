module

public import SFM.CenterUpdateSliceView
public import SFM.BaseFieldExteriorGuard

/-!
# Guarded sparse comparison windows at a changed reset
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
    (j : Reset.Design.Entries (Index g.size) (Position G g) n)
    (i' : (Q.design h).Groups j) (w : Sparse.Parity.Rows (n^2))

theorem reset_guard (hz : A.marks X b = A'.base.old)
    (hs : G.radius j.1.1 ≤ s.p (-960000) → A.piece X b j.1 = A'.piece X b j.1)
    (hf : (Q.design h).height j i' ≤ s.p (-11000000))
    (hr : ¬ (P.earlier Q he).charged Q.screen ((Q.design h).height j i') i'.2 w) :
    ∃ i : (P.resident Q he h).Groups j,
    ∃ p : SameStrip (P.project Q he) Q.projection (P.resident Q he h) (Q.design h) j i i' w,
      p.Guard h := by
  obtain ⟨i,p⟩ := P.reset_strip Q he h j i' w hz hs hr
  refine ⟨i,p,?_⟩
  have ht := hf.trans ((s.mono (by decide)).trans (Repair.third s).1)
  have ht' := p.height.trans_le ht
  intro l t
  unfold SameStrip.signal
  rw [Sparse.Board.names_small ht',Sparse.Board.names_small ht,p.q_eq]

theorem reset_slot (hz : A.marks X b = A'.base.old)
    (hs : A.piece X b j.1 = A'.piece X b j.1)
    (hf : G.radius j.1.1 ≤ s.p (-11000000))
    (hr : ¬ (P.earlier Q he).charged Q.screen ((Q.design h).height j i') i'.2 w) :
    ∃ i : (P.resident Q he h).Groups j,
    ∃ p : SameStrip (P.project Q he) Q.projection (P.resident Q he h) (Q.design h) j i i' w,
      p.Guard h := by
  refine P.reset_guard Q he h j i' w hz (fun _ => hs) ?_ hr
  exact ((Q.design h).sheets.grid j.1).period_le (j := j.2.1)
    (Reset.Design.half_slope _ _) i'.1.isLt |>.trans hf

theorem quiet_guard (Q : View X b A' W) (i' : (Q.design h).Groups j)
    (hg : A'.E.live = A.E.live ∨ A'.E.live.size < A.E.live.size)
    (hs : G.radius j.1.1 ≤ s.p (-960000) → A.piece X b j.1 = A'.piece X b j.1) :
    ∃ i : (P.resident Q he h).Groups j,
    ∃ p : SameStrip (P.project Q he) Q.projection (P.resident Q he h) (Q.design h) j i i' w,
      p.Guard h := by
  obtain ⟨i,p⟩ := P.quiet_strip he h j w Q i' hg hs
  exact ⟨i,p,p.guard_quiet h (P.same_marks Q) (P.same_position Q he) (P.same_live Q hg)⟩

end
end SFM.Prior.Control.MemoryAt.View
