module

public import SFM.LiveProgressRoutes
public import SFM.RelativeGainCanonical
public import SFM.SparseOrientation

/-!
# One finite catalog for all orientations

A split of every moving order is represented by the number of tiles
strictly before the inserted list. The catalog enumerates both directions,
both tape choices and the tuple of these indices. An entry for each
enumerated insertion provides every simultaneous cut used by the
permutation estimate. The catalog need not depend on the maximizing
setting or the ordinary test gains.
-/

@[expose] public section
namespace SFM.LiveProgress.Frame
open Finset Slab PressureAssembly
noncomputable section

variable {α ι σ β Ω : Type*} {W γ δ I F : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] [LinearOrder β]
  {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι} {A : Frame D r t Ω}
  [Fintype W] [DecidableEq W] [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
  {f : I → A.Card}

namespace Windows

abbrev Splits (L : Side α ι W γ) :=
  Σ z : L.Draw, ∀ k, Fin ((L.order z k).length + 1)

abbrev Choices (L : Side α ι W γ) (R : Side α ι W δ) := R.Draw × Splits L

variable (B : A.Windows W) (L : Side α ι W γ) (R : Side α ι W δ)

def insertion (x : Choices L R) : A.Card :=
  .mk B (R.atoms x.1)
    (fun k => (L.order x.2.1 k).take (x.2.2 k))
    (fun k => (L.order x.2.1 k).drop (x.2.2 k))

omit [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] in
theorem covers (u : R.Draw) (z : L.Draw) (l v : W → List (List ι))
    (he : ∀ k, l k ++ v k = L.order z k) :
    Card.mk B (R.atoms u) l v ∈ Set.range (B.insertion L R) := by
  let j (k : W) : Fin ((L.order z k).length + 1) :=
    ⟨(l k).length, by rw [← he, List.length_append]; omega⟩
  have hl : (fun k => (L.order z k).take (j k)) = l := by
    funext k
    change (L.order z k).take (l k).length = _
    rw [← he, List.take_left]
  have hv : (fun k => (L.order z k).drop (j k)) = v := by
    funext k
    change (L.order z k).drop (l k).length = _
    rw [← he, List.drop_left]
  refine ⟨(u, ⟨z,j⟩), ?_⟩
  change Card.mk B (R.atoms u) _ _ = _
  exact congrArg₂ (Card.mk B (R.atoms u)) hl hv

def Listed (f : I → A.Card) : Prop :=
  Set.range (B.insertion L R) ⊆ Set.range f ∧ Set.range (B.insertion R L) ⊆ Set.range f

variable {B L R}

omit [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] in
theorem Listed.left (hc : B.Listed L R f) (M : ∀ i, (f i).Entry)
    (u : R.Draw) (z : L.Draw) (l v : W → List (List ι))
    (he : ∀ k, l k ++ v k = L.order z k) :
    Nonempty (B.Placement (Card.settings M) (R.atoms u) l v) :=
  Card.in_catalog _ M (hc.1 (B.covers L R u z l v he))

omit [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] in
theorem Listed.right (hc : B.Listed L R f) (M : ∀ i, (f i).Entry)
    (z : L.Draw) (u : R.Draw) (l v : W → List (List ι))
    (he : ∀ k, l k ++ v k = R.order u k) :
    Nonempty (B.Placement (Card.settings M) (L.atoms z) l v) :=
  Card.in_catalog _ M (hc.2 (B.covers R L z u l v he))

end Windows

structure Pair (A : Frame D r t Ω) where
  {W γ δ : Type}
  [fin : Fintype W]
  [dec : DecidableEq W]
  [finL : Fintype γ]
  [decL : DecidableEq γ]
  [finR : Fintype δ]
  [decR : DecidableEq δ]
  B : A.Windows W
  L : Side α ι W γ
  R : Side α ι W δ

attribute [instance] Pair.fin Pair.dec Pair.finL Pair.decL Pair.finR Pair.decR

namespace Pair

abbrev Cases (p : A.Pair) := Windows.Choices p.L p.R ⊕ Windows.Choices p.R p.L

def card (p : A.Pair) : p.Cases → A.Card :=
  Sum.elim (p.B.insertion p.L p.R) (p.B.insertion p.R p.L)

variable (P : F → A.Pair)

abbrev Index := Σ i, (P i).Cases

def catalog (k : Index P) := (P k.1).card k.2

theorem listed (i : F) : (P i).B.Listed (P i).L (P i).R (catalog P) := by
  constructor
  · rintro _ ⟨x,rfl⟩
    exact ⟨⟨i,.inl x⟩,rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨⟨i,.inr x⟩,rfl⟩

theorem finite [Fintype F] : Finite (Index P) := by infer_instance

end Pair

namespace Windows
open Sparse Sparse.Parity
variable {K m k N : ℕ} {H : ℕ → ℕ} {h : A.Positive} {R : ℕ → ℝ}
  {U : Finset ι} {φ : ℕ → ι → ℝ} {ζ ε g : ℝ} {P : Plan D.q φ K m H R ζ U ε k}
  {Q : P.Decision A.ν.support (oracle A)} {i : Families K}
  {L : Side α ι (Rows m) γ} {V : Side α ι (Rows m) δ}

omit [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] in
theorem Listed.sparse (hc : (Plan.windows A Q i).Listed L V f)
    (M : ∀ j, (f j).Entry) (sides : Plan.Sides A Q i L V g)
    (hn : Fintype.card α ≤ N) (hg : g ≤ N)
    (hv : ∀ o, 0 < ((Plan.windows A Q i).tables h).volume o) :
    (Plan.windows A Q i).ProbeLayout h (Card.settings M) L V N g :=
  ⟨fun u => sides.left_orientation hn hg u (hc.left M u),
    fun z => sides.right_orientation hn hg z (hc.right M z),
    sides.nodupL, sides.nodupR, hv⟩

end Windows
end
end SFM.LiveProgress.Frame
