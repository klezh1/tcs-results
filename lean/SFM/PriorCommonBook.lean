module

public import SFM.PriorCommonRecord
public import SFM.FiniteMenuSparsePlan

/-!
# The register for reusable shifts

For each fine row we keep one fixed tuple. Restricting the posterior
never changes which tuple witnesses the register. At a compatible
row we transport exactly its phase indices.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Sparse.Parity InformationCost FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {Ω : Type} [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) (Index n) Ω} {R T R' T' : E.Row}
    {Z Z' : Finset (Index m)} {W : E.Watch R T Z} {Y : E.Watch R' T' Z'}
    {g g' : Ground m} (J : Projection W g) (J' : Projection Y g')
    (D : Design W.current E.slot n (mesh s)) (D' : Design Y.current E.slot n (mesh s))
    (f : Ω → Addr n → ℝ) (ρ : Labels (Fin n) (Fin m))
    (paid : List (Addr n)) (rows : Finset Ω) (h : Large s n)
    (j : Design.Entries (Index m) E.SlotIndex n)
    (i : D.Groups j) (i' : D'.Groups j) (w : Rows (n^2))
    (a : D.Word j i) (a' : D'.Word j i')


namespace Retainer
variable (C : Retainer s n Ω)

def presents (C : Retainer s n Ω) (J : Projection W g)
    (D : Design W.current E.slot n (mesh s)) (f : Ω → Addr n → ℝ)
    (ρ : Labels (Fin n) (Fin m)) (paid : List (Addr n)) (rows : Finset Ω)
    (h : Large s n) (j : Design.Entries (Index m) E.SlotIndex n)
    (i : D.Groups j) (w : Rows (n^2)) :=
  ∃ a : D.Word j i, SafePhase J D f ρ rows h j i w a ∧ C.claim J D ρ paid rows j i w a

def ready (C : Retainer s n Ω) (J : Projection W g)
    (D : Design W.current E.slot n (mesh s)) (f : Ω → Addr n → ℝ)
    (ρ : Labels (Fin n) (Fin m)) (paid : List (Addr n)) (rows : Finset Ω)
    (h : Large s n) :=
  ∀ j i w, D.height j i ≤ s.n ^ ((-1:ℝ)/3) → C.presents J D f ρ paid rows h j i w

variable {J J' D D' f ρ paid rows h j i i' w}

theorem pass (hc : C.ready J D f ρ paid rows h)
    (p : CommonStrip J J' D D' j i i' w) (hs : D'.height j i' ≤ s.n ^ ((-1:ℝ)/3)) :
    C.presents J' D' f ρ paid rows h j i' w := by
  obtain ⟨a,ha,hb⟩ := hc j i w (p.height.trans_le hs)
  let a' : D'.Word j i' := fun t => Fin.cast p.phaseCount (a t)
  have eq (t) : (a t).val = (a' t).val := rfl
  exact ⟨a',SafePhase.move (h := h) ha p eq,C.move hb p eq⟩

theorem restrict {m : List (Addr n)} {q : Finset Ω} (hc : C.ready J D f ρ paid rows h)
    (hp : paid ⊆ m) (hr : q ⊆ rows) : C.ready J D f ρ m q h := by
  intro j i w hs
  obtain ⟨a,ha,hb⟩ := hc j i w hs
  exact ⟨a,SafePhase.restrict (h := h) ha hr,C.extend hb hp hr⟩

def joint (A B : Retainer s n Ω) : Retainer s n Ω where
  claim J D ρ l q j i w a := A.claim J D ρ l q j i w a ∧ B.claim J D ρ l q j i w a
  extend h hp hr := ⟨A.extend h.1 hp hr,B.extend h.2 hp hr⟩
  move h p e := ⟨A.move h.1 p e,B.move h.2 p e⟩

end Retainer
end
end SFM.LiveProgress.Reset.Projection

@[expose] public section
namespace SFM.Prior.Control
open Finset RestrictionAudit InformationCost LiveProgress
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (Projection mesh)
open LiveProgress.Reset.Projection
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale} {G : Grid s n}
    {g : Ground n} {X : ι → SetAt n} {b : ℕ}
    {A W A' W' : MemoryAt s G ι g} (P : MemoryAt.View X b A W) (Q : MemoryAt.View X b A' W')
    (he : A.base.μ = A'.base.μ) (h : Large s n)
    {M : FiniteMenu.Global n} {f : ι → SetAt n → ℝ}
    {paid : List (SetAt n)} {rows : Finset ι} (C : Retainer s n ι)

def sideBook (G : Grid s n) (π : Input n ι) (M : FiniteMenu.Global n)
    (h : Large s n) (C : Retainer s n ι) : SideBook G π M h where
  held := fun {g₀} {_} {_} {_} P l q => C.ready P.projection (P.design h) (fun i => (π.sample i).val) g₀.labels l q h
  restrict hc hp hr := C.restrict hc hp hr

namespace MemoryAt.View
theorem earlier_phases (hc : C.ready P.projection (P.design h) f g.labels paid rows h) :
    C.ready (P.project Q he) (P.resident Q he h) f g.labels paid rows h :=
  (P.reduce Q he h (fun J D => C.ready J D f g.labels paid rows h)).mp hc

theorem quiet_phases (Q : View X b A' W)
    (hg : A'.E.live = A.E.live ∨ A'.E.live.size < A.E.live.size)
    (hc : C.ready P.projection (P.design h) f g.labels paid rows h) :
    C.ready Q.projection (Q.design h) f g.labels paid rows h := by
  intro j i' w hs
  let he := P.same_birth Q
  obtain ⟨i,p⟩ := P.quiet_common he h j w Q i' hg
  exact C.pass (P.earlier_phases Q he h C hc) p hs

include he in
theorem reset_phases (hz : A.marks X b = A'.base.old)
    (hc : C.ready P.projection (P.design h) f g.labels paid rows h)
    (j) (i' : (Q.design h).Groups j) (w) (hs : (Q.design h).height j i' ≤ s.n ^ ((-1:ℝ)/3))
    (hr : ¬ (P.earlier Q he).charged Q.screen ((Q.design h).height j i') i'.2 w) :
    C.presents Q.projection (Q.design h) f g.labels paid rows h j i' w := by
  obtain ⟨i,p⟩ := P.reset_common Q he h j i' w hz hr
  exact C.pass (P.earlier_phases Q he h C hc) p hs

end MemoryAt.View
end
end SFM.Prior.Control
