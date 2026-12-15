module

public import SFM.LiveProgressRecorded

/-!
# Sparse placements in one insertion catalog

The geometric description of each pair of side orders is independent
of the prices and of the observations in the experiment. Once every
insertion has a setting, the canonical observation is fixed. Its gain
test is required only when all the retained volumes are positive.
-/

@[expose] public section
namespace SFM.LiveProgress.Frame.Windows.ProbeLayout
open PressureAssembly Slab
noncomputable section

variable {α ι σ β Ω I W γ δ E : Type} [Fintype α] [Fintype ι] [Fintype σ]
    [DecidableEq α] [DecidableEq ι] [LinearOrder β] {D : Layout α ι σ}
    {r : α ↪ β} {t : Slab.Scale ι} {A : Frame D r t Ω} {B : A.Windows W} {h : A.Positive}
    [Fintype W] [DecidableEq W] {J : I → Type} {S : ∀ i, A.Setting (J i)}
    {L : Side α ι W γ} {R : Side α ι W δ} {N : ℕ} {g : ℝ}
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]

def Launched (C : B.ProbeLayout h S L R N g) (s : Budget.Scale) (T : Tests E) :=
  C.recording.Launch s T

theorem witnesses {C : B.ProbeLayout h S L R N g} {s : Budget.Scale} {T : Tests E}
    (e : C.Launched s T) :
    ∃ (Z : Type) (_ : Fintype Z) (P : B.Recording h S L R Z N g), P.Launch s T :=
  ⟨Pick L R, inferInstance, C.recording, e⟩

end
end SFM.LiveProgress.Frame.Windows.ProbeLayout

namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity PressureAssembly SFM.LiveProgress.Frame
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (Y : R.Plans P) (Q : Strips.Decisions A Y)
  (j : Entries V κ n) (i : R.Groups j)

structure Tile (b : ℝ) where
  {γ δ : Type}
  [finL : Fintype γ]
  [decL : DecidableEq γ]
  [finR : Fintype δ]
  [decR : DecidableEq δ]
  L : Side α P.Index (Rows (n^2)) γ
  M : Side α P.Index (Rows (n^2)) δ
  g : ℝ
  sides : Plan.Sides A (Q j) i L M g
  slots : R.Slots P j i b L

attribute [instance] Tile.finL Tile.decL Tile.finR Tile.decR

namespace Tile

variable {R P A Y Q j i} {b : ℝ} (X : R.Tile P A Y Q j i b)

def pair : A.Pair := ⟨R.windows P A Y Q j i,X.L,X.M⟩

def coef (N : ℕ) := Sparse.weight N (gap V n) X.g

theorem coef_nn (N : ℕ) : 0 ≤ X.coef N :=
  Sparse.weight_nn N (zero_le_one.trans (Sparse.loss_ge one_le_two
    (R.sheets.grid j.1).positive (R.sheets.grid j.1).lt_one))
      ((Nat.cast_nonneg _).trans (X.sides.groupsL 0))

variable {I E : Type} [Fintype I] {f : I → A.Card} {h : A.Positive} {T : Tests E}
  {N : ℕ}

abbrev Listed (f : I → A.Card) := (R.windows P A Y Q j i).Listed X.L X.M f

omit [Fintype I] in
theorem layout (h : A.Positive) (hc : X.Listed f) (F : ∀ u, (f u).Entry)
    (hn : Fintype.card α ≤ N) (hg : X.g ≤ N)
    (hv : ∀ o, 0 < ((R.windows P A Y Q j i).tables h).volume o) :
    (R.windows P A Y Q j i).ProbeLayout h (Card.settings F) X.L X.M N X.g :=
  Windows.Listed.sparse hc F X.sides hn hg hv

def Offered (h : A.Positive) (T : Tests E)
    (hc : X.Listed f) (F : ∀ u, (f u).Entry) (hn : Fintype.card α ≤ N) (hg : X.g ≤ N) :=
  ∀ hv, (X.layout h hc F hn hg hv).Launched s T

theorem test (O : P.OnRows A) (hl : gap V n ≤ s.p 1)
    (hb : divisions V n d ≤ b) (hB : b ≤ s.p 1)
    (hs : H.G.factor j.1 ^ 2 * ((H.G.outside j.1)ᶜ.card : ℝ) ≤ s.p (-16))
    (grid : (R.windows P A Y Q j i).Grid s)
    (hc : X.Listed f) (F : ∀ u, (f u).Entry)
    (hn : Fintype.card α ≤ N) (hg : X.g ≤ N) (hN : s.n ≤ N)
    (ha : X.Offered h T hc F hn hg) :
    (R.windows P A Y Q j i).SparseTest s T h (Card.settings F) (R.height j i) (X.coef N) := by
  refine ⟨grid, X.coef_nn N, fun hv => ?_⟩
  obtain ⟨Z,_,K,hK⟩ := Windows.ProbeLayout.witnesses (ha hv)
  exact R.trial P A Y Q j i O hl hb hB hs X.sides X.slots K hK hN

end Tile
end
end SFM.LiveProgress.Reset.Design
