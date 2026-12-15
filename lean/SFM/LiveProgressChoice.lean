module

public import SFM.LiveProgressAtoms

/-!
# Simultaneous survey plans for the complete design

The active interpretation of every fold is fixed before the oracle
is read. A selected ticket for each occupied window determines its
activation law and four-corner mass. Only the measured total uses
all these decisions.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)

abbrev Entries (V κ : Type) [Fintype V] (n : ℕ) := Strips.Entries V κ n
abbrev Coordinates (V κ : Type) [Fintype V] (n d : ℕ) := Core V d ⊕ Entries V κ n

def extra := Strips.extra H.G (lift P) (slope V d) (fun _ => fraction V n)
  (Repair.Dyadic.unit d) R.sheets.depth R.sheets.data

def Distortion (V : Type) [Fintype V] (d : ℕ) :=
  Sparse.distortion (Fintype.card V) (slope V d)

def embedding (hf : Embedding.factor P.Index (Coordinates V κ n d) (Distortion V d)
    ≤ s.p 1 / 32) : Embedding P.metric (Coordinates V κ n d) (32 * s.p (-1)) :=
  Embedding.union (install P) R.sheets.valid ((s.positive _).trans_le R.room.slope_min)
    (slope_max V d) (R.separates P) hf

theorem coordinates (hf : Embedding.factor P.Index (Coordinates V κ n d) (Distortion V d)
    ≤ s.p 1 / 32) :
    (R.embedding P hf).fields = Sum.elim (R.base P) (R.extra P) :=
  Strips.combined_eq

abbrev Groups (j : Entries V κ n) :=
  Strips.kinds H.G (slope V d) (Repair.Dyadic.unit d) R.sheets.depth j

def height := Strips.height H.G (slope V d) (Repair.Dyadic.unit d)
  R.sheets.depth (n := n)

abbrev Plans :=
  Strips.Plans H.G (lift P) P.layout.q (slope V d) (fun _ => fraction V n)
    (Repair.Dyadic.unit d) R.sheets.depth R.sheets.data

theorem plans : Nonempty (R.Plans P) :=
  Strips.plans R.sheets.valid
    (fun i => ⟨H.q_range (P.mark i),aligned P R.mesh i⟩)

abbrev scale (P : H.Active α) (k : κ) := (boost_floor P k (s.p (-14912000))).scale

variable [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (Y : R.Plans P) (Q : Strips.Decisions A Y)

def windows (j : Entries V κ n) (i : R.Groups j) := Strips.families A Y Q j i

def total (o : Ω) := A.integral (R.base P) o + Strips.charge A Y Q o

def bills (j : Entries V κ n) (i : R.Groups j) (w : Rows (n ^ 2)) (o : Ω) :=
  (Y j).survey.bill (Sparse.oracle A o) i w

theorem profile (hm : ∀ o ∈ A.ν.support, A.B o = R.total P A Y Q o) :
    A.Profile (R.base P) (R.extra P) (R.windows P A Y Q) R.height (R.bills P A Y) :=
  Strips.actual A Y Q (install P) rfl R.sheets.valid (R.separates P)
    R.room.slope_lower (slope_budget V d) hm

end
end SFM.LiveProgress.Reset.Design
