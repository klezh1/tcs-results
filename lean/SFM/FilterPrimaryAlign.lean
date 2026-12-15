module
public import SFM.FilterPrimarySegment
public import SFM.FilterMeshField
public import SFM.BaseFieldProbe

/-!
# Identifying the measured order with the launched primary window

The same threshold is used for both pressure probes and for every
ordered installation. This identification is independent of the
phase used for ordering the labels inside each signed band.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot
open Widths Interleave
open scoped Classical
noncomputable section

variable {V Ω σ κ α β W : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (U : Frame P.layout r (scale P k) Ω)
  (w : W → Window V d) (Z : ∀ a, R.offerAt P U (w a))

def seed (a : W) : Region (width (w a).1) (w a).2 P.layout.q :=
  let h := (R.field_sides P U w Z a).1
  ⟨h.choose,R.field_inside P U w Z a (.inl h.choose_spec)⟩

variable (x : ∀ a, Region (width (w a).1) (w a).2 P.layout.q)
  (hA : 0 < A) (phase : W → Fin (phases d))

def scenes (a : W) :=
  R.primaryScene P (w a).1 (x a) hA ((Z a).y,phase a)

theorem primary_align :
    BaseField.Align (R.field P U w Z) P.layout.q (R.scenes P U w Z x hA phase)
      (fun a => block P.layout (width (w a).1) (w a).2) :=
  ⟨fun a i => R.pilot_left P (w a).1 (x a) hA ((Z a).y,phase a) (Z a).lower (Z a).upper i,
   fun a i => R.pilot_right P (w a).1 (x a) hA ((Z a).y,phase a) (Z a).lower (Z a).upper i⟩

theorem primary_before (a : W) :
    prior P.layout (width (w a).1) (w a).2 ∪ cover P.layout.A
      ((R.scenes P U w Z x hA phase a).band (block P.layout (width (w a).1) (w a).2) 3) =
      ((R.field P U w Z).windows U).pre a :=
  R.primary_predecessor P (w a).1 (x a) hA ((Z a).y,phase a) (Z a).lower (Z a).upper

theorem primary_mass (a : W) (o : Ω) :
    (R.scenes P U w Z x hA phase a).gap (U.V o).f
      (prior P.layout (width (w a).1) (w a).2) (block P.layout (width (w a).1) (w a).2) =
      ((R.field P U w Z).windows U).mass a o :=
  R.primary_gap P (w a).1 (x a) hA ((Z a).y,phase a) (Z a).lower (Z a).upper (U.V o).f

end
end SFM.LiveProgress.Reset.Design
