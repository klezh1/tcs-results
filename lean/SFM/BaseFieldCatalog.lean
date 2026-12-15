module

public import SFM.BaseFieldPayment
public import SFM.BaseFieldProbe
public import SFM.LiveProgressMargins

/-!
# Common catalog for the pressure and price arguments

Each card represents one choice of both permutation tapes and a
simultaneous cut of all moving lists. Its entry carries the setting
proved by the actual comparison ledgers. The reference has no cut
and remains the separate zero-loss setting.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Slab SlabSlack LiveProgress PressureAssembly Interleave
open LiveProgress.Frame
open scoped Classical
noncomputable section

variable {α ι W σ β Ω E : Type} [Fintype α] [Fintype ι] [Fintype σ]
    [DecidableEq α] [DecidableEq ι] [LinearOrder β]
    {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}
    {V : Frame D r t Ω} {s : Budget.Scale} {Y : Tests E}
    {h : V.Positive} {L : ℝ}

/-- The information supplied by one measured setting. -/
structure Receipt (c : V.Card) (s : Budget.Scale) (Y : Tests E) (h : V.Positive) (L : ℝ) where
  entry : c.Entry
  loss : ∀ o ∈ V.ν.support, entry.setting.μ.mean (fun j =>
    orderLoss (V.V o) (entry.setting.b o j)) ≤ L * V.B o
  prices : entry.setting.PriceTests s Y h

def Presented (A : V.Pair) (s : Budget.Scale) (Y : Tests E) (h : V.Positive) (L : ℝ) :=
  ∀ i, Nonempty (Receipt (A.card i) s Y h L)

variable {B Z : W → Type} [∀ w, Fintype (B w)] [∀ w, DecidableEq (B w)]
    [∀ w, Fintype (Z w)] {R : ∀ w, Scene α ι (B w) (Z w)}
    {l : W → List ι} {T : ∀ w, (R w).Design (l w)}
    {P : W → Finset α} {X : V.Windows W} {rep : ι → α}
    [Fintype W] [DecidableEq W]

def Deck.pair (G : Deck T rep) (X : V.Windows W) : V.Pair :=
  ⟨X,G.left.side,G.right.side⟩

namespace Booking
variable (S : Booking T X P s) (U : Padding D.A l P D.order) (H : S.Funding L)

def Priced (Y : Tests E) (h : V.Positive) :=
  ∀ (v : W → List ι) (hv : ∀ w, (T w).Allowed (v w)),
    ((S.execution hv U).plan.setting (S.payment hv U H)).PriceTests s Y h

def receipt (hc : S.Priced U H Y h) (v : W → List ι) (a b : W → List (List ι))
    (hv : ∀ w, (T w).Allowed (inserted (v w) (a w) (b w))) :
    Receipt (Card.mk X v a b) s Y h L where
  entry := U.entry V (S.book (v := fun w => inserted (v w) (a w) (b w)) hv) X v a b
    rfl (S.payment hv U H) (fun w => ⟨_,_,rfl,S.predecessor w⟩)
  loss := S.orders hv U H
  prices := hc _ hv

theorem present (hc : S.Priced U H Y h) (G : Deck T rep) :
    Presented (G.pair X) s Y h L := by
  intro i
  rcases i with ⟨τ,π,c⟩|⟨π,τ,c⟩
  · exact ⟨S.receipt U H hc (G.right.side.atoms τ)
      (fun w => (G.left.side.order π w).take (c w))
      (fun w => (G.left.side.order π w).drop (c w))
      (fun w => G.insert_left π τ w (List.take_append_drop _ _))⟩
  · exact ⟨S.receipt U H hc (G.left.side.atoms π)
      (fun w => (G.right.side.order τ w).take (c w))
      (fun w => (G.right.side.order τ w).drop (c w))
      (fun w => G.insert_right π τ w (List.take_append_drop _ _))⟩

end Booking

namespace Catalog
variable {I J : Type} (primary : I → V.Pair) (sparse : J → V.Pair)

def pairs : I ⊕ J → V.Pair := Sum.elim primary sparse

abbrev Index := Pair.Index (pairs primary sparse)

def list := Pair.catalog (pairs primary sparse)

theorem primary_listed (i : I) : (primary i).B.Listed (primary i).L (primary i).R
    (list primary sparse) :=
  Pair.listed (pairs primary sparse) (.inl i)

theorem sparse_listed (j : J) : (sparse j).B.Listed (sparse j).L (sparse j).R
    (list primary sparse) :=
  Pair.listed (pairs primary sparse) (.inr j)

@[instance_reducible] def finite [Fintype I] [Fintype J] : Fintype (Index primary sparse) := by
  letI := Pair.finite (pairs primary sparse)
  exact Fintype.ofFinite _

variable (p : ∀ i, Presented (primary i) s Y h L)
    (q : ∀ j, Presented (sparse j) s Y h L)

def collection (i : Index primary sparse) : Receipt (list primary sparse i) s Y h L := by
  rcases i with ⟨i,k⟩
  cases i with
  | inl i => exact (p i k).some
  | inr j => exact (q j k).some

def entries (i : Index primary sparse) := (collection primary sparse p q i).entry

theorem loss (i : Index primary sparse) (o : Ω) (ho : o ∈ V.ν.support) :
    (entries primary sparse p q i).setting.μ.mean (fun j =>
      orderLoss (V.V o) ((entries primary sparse p q i).setting.b o j)) ≤ L * V.B o :=
  (collection primary sparse p q i).loss o ho

theorem prices (i : Index primary sparse) :
    (entries primary sparse p q i).setting.PriceTests s Y h :=
  (collection primary sparse p q i).prices

end Catalog
end
end SFM.BaseField
