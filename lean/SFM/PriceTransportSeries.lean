module

public import SFM.PriceTransportLevel
public import SFM.PriceTransportTimedMarks

/-!
# From a paid mesh series to one absolute-price draw

All levels use the same phase. The certificates for calibration are
needed only for the mean and the envelope. The query and disclosure
bounds, the signed-pair law and the pathwise bound hold without any
conditioning on calibration.
-/

@[expose] public section
namespace SFM.PriceTransport.Model
open Finset Slab SlabSlack MeasuredSample Transport
open MeasuredSample.Mesh.Bin
open scoped Classical
noncomputable section

variable {α β γ ι Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder γ]
    (A : Model α β γ ι Z)

abbrev Series (N : ℕ) (t : ℝ) := ∀ i : Fin (N+1), A.RecordAt i t

def Saved (N L R k : ℕ) (t : ℝ) (h : History β) (a : A.Series N t) :=
  (0 ≤ t ∧ t ≤ 1) ∧ ∀ i : Fin (N+1), A.Ready i t h ∧ (A.rows i t).Stored L R k h (a i)

def Correct (N L : ℕ) (t : ℝ) (f : Table β) (a : A.Series N t) :=
  ∀ i : Fin (N+1), (A.rows i t).Correct L f (a i)

def amounts (N L J : ℕ) (t : ℝ) (a : A.Series N t) (i : Fin (N+1)) :=
  A.amount i t (a i) L J

def marks (N L J : ℕ) (t : ℝ) (a : A.Series N t) (i : Fin (N+1)) :=
  A.mark i t (a i) L J

def cap (N L J B : ℕ) (t : ℝ) (a : A.Series N t) :=
  Mesh.charge (A.amounts N L J t a) B

def pair (N L J B : ℕ) (t : ℝ) (a : A.Series N t) :=
  Mesh.absolute A.rank A.radii A.fields t (A.amounts N L J t a) (A.marks N L J t a) B

variable {A} {N L R k J B m : ℕ} {C t : ℝ} {h : History β} {f : Table β}
  {a : A.Series N t}

theorem Ready.extend {n : ℕ} (hr : A.Ready n t h) {l : History β} (hl : h ⊆ l) :
    A.Ready n t l := by
  have hs : h.toFinset ⊆ l.toFinset := fun _ hx =>
    List.mem_toFinset.mpr (hl (List.mem_toFinset.mp hx))
  exact ⟨fun s i c => hs (hr.covers s i c), hr.ties.trans hs⟩

variable (hs : A.Saved N L R k t h a) (u : Rate ι m L J C)

include hs u

theorem Saved.paid (i : Fin (N+1)) :
    MeasuredSample.Mesh.Piece h (calls α L J) (A.amounts N L J t a i) (A.marks N L J t a i) :=
  (hs.2 i).1.paid hs.1.1 hs.1.2 u (hs.2 i).2

theorem Saved.measured : Measured h (A.cap N L J B t a) :=
  Mesh.measured_charge fun i => (hs.paid u i).measured

theorem Saved.nonneg (hf : IsSubmodular f) (i : Fin (N+1)) :
    0 ≤ A.amounts N L J t a i f :=
  (hs.paid u i).nonneg f hf

theorem Saved.cap_nn (hf : IsSubmodular f) : 0 ≤ A.cap N L J B t a f :=
  Mesh.charge_nn (hs.nonneg u hf)

theorem Saved.real (hf : IsSubmodular f) (i : Fin (N+1)) :
    Realized (A.marks N L J t a i) f :=
  realized (hs.paid u i).paid hf

theorem Saved.timed (hB : 0 < B) :
    Timed h (calls α L J) (bits α ι Z m L J + (N+1))
      (reader β (Option ι)) (A.pair N L J B t a).payoff :=
  Mesh.timed A.rank hB (fun i => (hs.paid u i).measured)
    (fun _ hf => hs.nonneg u hf) (fun i => (hs.2 i).1.timed hs.1.1 hs.1.2 u (hs.2 i).2)

theorem Saved.valid (hB : 0 < B) (hf : IsSubmodular f) :
    (A.pair N L J B t a).Valid (point f) :=
  Route.valid (Mesh.radius_pos hB) (hs.nonneg u hf) (hs.real u hf)

omit hs u in
theorem pair_zero (hz : A.cap N L J B t a f = 0) (i : Fin (A.pair N L J B t a).n) :
    (A.pair N L J B t a).coeff f i = 0 :=
  Mesh.zero A.rank hz i

theorem Saved.envelope (hf : IsSubmodular f) (ha : A.Correct N L t f a) :
    A.cap N L J B t a f ≤ Mesh.envelope A.rank A.radii A.center A.live (A.table f)
      (A.reference f) A.tieValues (multiplier α Z L J) N B t :=
  Mesh.charge_le A.rank A.radii A.center A.live (A.table f) (A.reference f) A.tieValues
    (fun i => (hs.2 i).1.bound hs.1.1 hs.1.2 hf u (ha i))

variable {D : ι → ι → ℝ} {C₀ L₀ δ : ℝ} (hg : Mesh.Geometry D A.radii A.fields C₀ L₀)
    (hB : 2*C₀ + 2 ≤ (B : ℝ)) (hf : IsSubmodular f)

include hg hB hf

theorem Saved.bound (i : Fin (A.pair N L J B t a).n) :
    let d := A.pair N L J B t a
    |d.coeff f i| * Travel.cost D A.radii (d.left f i) (d.right f i) ≤ A.cap N L J B t a f := by
  refine (hg.bounded A.rank hs.1.2 hB (hs.nonneg u hf) (hs.real u hf) i).trans ?_
  have hn := hs.cap_nn (B := B) u hf
  unfold cap Mesh.charge at hn ⊢
  linarith only [hn]

variable (hFine : Mesh.Fine D A.radii C₀ N) (ha : A.Correct N L t f a)
    (hε : (m:ℝ)^(-C) ≤ δ * ((B:ℝ) * Mesh.scale N)) (hδ : 0 ≤ δ)

include hFine ha hε hδ

theorem Saved.bias :
    ∑ x, |Slab.balanced (A.reference f) x - (A.pair N L J B t a).mean f x| ≤
      δ * A.cap N L J B t a f :=
  hg.accurate A.rank hs.1.2 hB (hs.nonneg u hf) (hs.real u hf) hFine hε hδ
    (fun i => (hs.2 i).1.accuracy hs.1.1 hs.1.2 hf u (hs.2 i).2 (ha i))

theorem Saved.pays (hsmall : δ ≤ 1/8) :
    W (Travel.cost D A.radii) (Slab.balanced (A.reference f)) ≤ A.cap N L J B t a f :=
  hg.pays A.rank hs.1.2 hB (hs.nonneg u hf) (hs.real u hf) hFine hε hδ
    (fun i => (hs.2 i).1.accuracy hs.1.1 hs.1.2 hf u (hs.2 i).2 (ha i)) hsmall

end
end SFM.PriceTransport.Model
