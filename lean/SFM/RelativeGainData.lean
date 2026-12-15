module

public import SFM.BaseFieldPortfolio
public import SFM.BaseFieldReceipt
public import SFM.LiveProgressController

/-!
# Simultaneous pressure tests on a retained frame

Use one catalog for every primary pair and every sparse tile. The
price bound therefore uses the same maximum in every invocation of
the pressure argument. A test of the unchanged order is separate.
-/

@[expose] public section
namespace SFM.Prior.Control.Receipts
open Finset InformationCost LiveProgress RestrictionAudit LiveProgress.Reset
open CenterUpdate InternalPrice BaseField
open scoped Classical
noncomputable section

variable {n T d : ℕ} {s : Budget.Scale}
    {Ω β σ V κ : Type} [Fintype Ω] [Fintype σ] [Fintype V] [Fintype κ]
    [DecidableEq V] [LinearOrder β] {J : Ground n → Type}
    {M : FiniteMenu.Global n} {x : Ω → {f : SetAt n → ℝ // IsSubmodular f}}
    (B : Type) [Fintype B] {u : Node T Ω J} {hu : u.positive}
    {g : Ground n} {E : Epoch g Ω} {ha : E.admitted (u.rows hu) s}
    {H : Current s V Ω σ κ} {k : κ} {R : Design H k n d}
    {P : H.Active (Fin E.restriction.size)} {r : Fin E.restriction.size ↪ β}
    {C : Site.Reached (supported (u.rows hu) E.keep (E.retained_pos _ s ha))
      (fun a => (x a).val) M.target u.paid E.restriction P.layout}
    {U : C.site.Measurements r (Design.scale P k)} {Y : R.Plans P}
    (D : Receipts M x u hu E R P Y)
    (h : U.frame.Positive) (O : P.OnRows U.frame)
    (hp : U.frame.PaidTerms M (fun a => (x a).val) u.paid)
    (large : Large s n) (hc : Fintype.card H.Survivor ≤ n)

variable (outside : Outside (ha := ha) B h)
include D O hp large hc outside

theorem data (Q : Strips.Decisions U.frame Y) {b : ℝ}
    (X : ∀ j i, R.Tile P U.frame Y Q j i b) {N : ℕ} {L K : ℝ}
    (primary : Portfolio U.frame s (testsAt M x B s u hu) h L (U.frame.integral (R.base P)))
    (q : ∀ j i, Presented (X j i).pair s (testsAt M x B s u hu) h L)
    (hf : Embedding.factor P.Index (Design.Coordinates V κ n d) (Design.Distortion V d)
      ≤ s.p 1 / 32)
    (hm : ∀ o ∈ U.frame.ν.support, U.frame.B o = R.total P U.frame Y Q o)
    (pilot : U.frame.PilotCap s (R.both P)) (hN : (U.frame.N : ℝ) ≤ s.p 160001)
    (hL : 4 + 2 * (Fintype.card (Design.Entries V κ n) : ℝ) ≤ L)
    (hk : 9 ≤ K) (hd : (Nat.clog 2 (Fintype.card P.Index) : ℝ) + 1 ≤ K)
    (hl : L ≤ K) (hK : 128 * K ^ 3 ≤ s.p 1)
    (slabs : U.frame.SlabTest s (testsAt M x B s u hu))
    (loss : Design.gap V n ≤ s.p 1)
    (hb : Design.divisions V n d ≤ b) (hB : b ≤ s.p 1)
    (hs : ∀ a, H.G.factor a ^ 2 * ((H.G.outside a)ᶜ.card : ℝ) ≤ s.p (-16))
    (hg : ∀ j i, (X j i).g ≤ N) (hn' : s.n ≤ N)
    (cost : (∑ j, ∑ i, (X j i).coef N) ≤ s.p 1) :
    U.frame.Data s (testsAt M x B s u hu) h := by
  let sparse : (Σ j : Design.Entries V κ n, R.Groups j) → U.frame.Pair :=
    fun a => (X a.1 a.2).pair
  have qs : ∀ j, Presented (sparse j) s (testsAt M x B s u hu) h L := fun j => q j.1 j.2
  let _ := Catalog.finite primary.pairs sparse
  let F := Catalog.entries primary.pairs sparse primary.presented qs
  have listed : ∀ j i, (X j i).Listed (Catalog.list primary.pairs sparse) :=
    fun j i => Catalog.sparse_listed primary.pairs sparse ⟨j,i⟩
  exact current_data M x B u hu E ha R P C U Y Q X F D h O hf hm hp pilot hN hL
    (Catalog.loss primary.pairs sparse primary.presented qs) hk hd hl hK
    (D.priced_reference (ha := ha) B h O hp large hc outside)
    (Catalog.prices primary.pairs sparse primary.presented qs) slabs
    (primary.use_catalog F (Catalog.primary_listed primary.pairs sparse))
    loss hb hB hs listed hg hn' cost

end
end SFM.Prior.Control.Receipts
