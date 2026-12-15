module

public import SFM.CenterUpdateSliceFields
public import SFM.RepairPortOrdinal
public import SFM.FilterMeshField
public import SFM.FilterPilotWindow

/-!
# Chaining primary pilot certificates across clean visits

The local ordinal includes all ties in the full enlarged cell. A
retained calibration can be transferred through any number of changes
elsewhere, even though the ambient label sets need not agree.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open BaseField BaseField.Windows FilterMesh FilterPilot
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m d : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' R'' T'' : E.Row}
    {Z Z' Z'' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {Y' : E.Watch R'' T'' Z''}
    {g g' g'' : Ground m} {J : Projection W g} {J' : Projection Y g'}
    {J'' : Projection Y' g''} {k k' k'' : E.SlotIndex}
    {D : Design W.current k n d} {D' : Design Y.current k' n d}
    {D'' : Design Y'.current k'' n d} {a b : ℝ}

theorem Clean.Fixed.refl (J : Projection W g) (D : Design W.current k n d) (a b : ℝ) :
    (Clean.refl J a b).Fixed D D :=
  (Clean.refl J a b).fixed_quiet D D (fun _ _ _ => rfl) rfl

theorem Clean.Fixed.trans {C : Clean J J' a b} {C' : Clean J' J'' a b}
    (p : C.Fixed D D') (q : C'.Fixed D' D'') : (C.trans C').Fixed D D'' where
  bank i j z := by
    rw [p.bank, q.bank, ← C'.mark_eq, ← C.mark_eq, ← (C.trans C').mark_eq]
  aux i u := by
    rw [p.aux,q.aux, ← C'.mark_eq, ← C.mark_eq, ← (C.trans C').mark_eq]

variable (J J' D D') (w : Window (Index m) d)
local notation "h₀" => FilterMesh.width (Sigma.fst w)
local notation "low" => BaseField.Windows.lo h₀ (Sigma.snd w) - h₀/4
local notation "high" => BaseField.Windows.hi h₀ (Sigma.snd w) + h₀/4

structure SamePrimary : Prop where
  clean : Clean J J' low high
  fixed : clean.Fixed D D'

namespace SamePrimary

theorem refl : SamePrimary J J D D w :=
  ⟨Clean.refl J _ _,Clean.Fixed.refl J D _ _⟩

variable {J J' D D' w}
    (p : SamePrimary J J' D D' w)

include p in
theorem trans (q : SamePrimary J' J'' D' D'' w) : SamePrimary J J'' D D'' w :=
  ⟨p.clean.trans q.clean,p.fixed.trans q.fixed⟩

theorem quiet (C : Clean J J' low high)
    (hbank : ∀ j z i, (D.bank j).raw z i = (D'.bank j).raw z i)
    (haux : D.aux = D'.aux) : SamePrimary J J' D D' w :=
  ⟨C,C.fixed_quiet D D' hbank haux⟩

theorem reset (C : Clean J J' low high) (hZ : Z ⊆ Z')
    (hm : ∀ i : Segment J low high, J.delegate i ∉ Y.moved)
    {v : Reference m d} (h : Uses D v) (h' : Uses D' v)
    (hk : s.p (-960000) < W.current.G.factor k)
    (hk' : s.p (-960000) < Y.current.G.factor k') : SamePrimary J J' D D' w :=
  ⟨C,C.fixed_reset D D' hZ hm h h' hk hk'⟩

include p in
theorem hOrd :
    (block J.active.layout h₀ w.2).length = (block J'.active.layout h₀ w.2).length :=
  p.clean.window_size h₀ w.2

theorem hq (i : Fin (block J.active.layout h₀ w.2).length) :
    J.active.layout.q ((block J.active.layout h₀ w.2).get i) =
      J'.active.layout.q ((block J'.active.layout h₀ w.2).get (Fin.cast p.hOrd i)) :=
  p.clean.ordinal_q h₀ w.2 i

theorem hz (z : Core (Index m) d ⊕ Sparse.Slot (Fintype.card (Index m)))
    (i : Fin (block J.active.layout h₀ w.2).length) :
    D.both J.active z ((block J.active.layout h₀ w.2).get i) =
      D'.both J'.active z ((block J'.active.layout h₀ w.2).get (Fin.cast p.hOrd i)) := by
  have hh := p.clean.signed_eq D D' p.fixed (windowIso J h₀ w.2 i) z
  rw [p.clean.ordinal h₀ w.2 i] at hh
  exact hh

theorem angle (i : Fin (block J.active.layout h₀ w.2).length) :
    Windows.pull D.bank (plateau d) (lift J.active) w.1 ((block J.active.layout h₀ w.2).get i) =
      Windows.pull D'.bank (plateau d) (lift J'.active) w.1
        ((block J'.active.layout h₀ w.2).get (Fin.cast p.hOrd i)) := by
  have hh := p.clean.pull_eq D D' p.fixed (windowIso J h₀ w.2 i) w.1
  rw [p.clean.ordinal h₀ w.2 i] at hh
  exact hh

end SamePrimary
end
end SFM.LiveProgress.Reset.Projection

