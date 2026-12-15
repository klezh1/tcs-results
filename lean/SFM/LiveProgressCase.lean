module

public import SFM.LiveProgressOffer
public import SFM.LiveProgressCurrent

/-!
# One positive branch at an installed center

The same chosen insertion catalog is used for both families of fields
and both kinds of prices. Its values are averaged over the same rows as
the physical observations. No estimate on the resulting maximum is input.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity PressureAssembly SFM.LiveProgress.Frame SlabSlack
open scoped Classical
noncomputable section

variable {V Ω σ κ α β I E : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (Y : R.Plans P) (Q : Strips.Decisions A Y) {b : ℝ}
  (X : ∀ j i, R.Tile P A Y Q j i b)
  [Fintype I] {f : I → A.Card} (F : ∀ u, (f u).Entry) {N : ℕ}
  {h : A.Positive} {T : Tests E}

theorem history
    (O : P.OnRows A)
    (hf : Embedding.factor P.Index (Coordinates V κ n d) (Distortion V d) ≤ s.p 1 / 32)
    (hm : ∀ o ∈ A.ν.support, A.B o = R.total P A Y Q o)
    (pilot : A.PilotCap s (R.both P)) (hN : (A.N : ℝ) ≤ s.p 160001)
    {L K : ℝ} (hL : 4 + 2 * (Fintype.card (Entries V κ n) : ℝ) ≤ L)
    (hord : ∀ u, ∀ o ∈ A.ν.support,
      (F u).setting.μ.mean (fun j => orderLoss (A.V o) ((F u).setting.b o j)) ≤ L * A.B o)
    (hk : 9 ≤ K) (hd : (Nat.clog 2 (Fintype.card P.Index) : ℝ) + 1 ≤ K)
    (hl : L ≤ K) (hK : 128 * K ^ 3 ≤ s.p 1)
    (reference : A.reference.PriceTests s T h)
    (prices : ∀ u, (F u).setting.PriceTests s T h)
    (slabs : A.SlabTest s T)
    (primary : A.Primary s T h (Card.settings F) (A.integral (R.base P)))
    (loss : gap V n ≤ s.p 1) (hb : divisions V n d ≤ b) (hB : b ≤ s.p 1)
    (hs : ∀ u, H.G.factor u ^ 2 * ((H.G.outside u)ᶜ.card : ℝ) ≤ s.p (-16))
    (grid : ∀ j i, (R.windows P A Y Q j i).Grid s)
    (hc : ∀ j i, (X j i).Listed f)
    (hn : Fintype.card α ≤ N) (hg : ∀ j i, (X j i).g ≤ N) (hn' : s.n ≤ N)
    (cost : (∑ j, ∑ i, (X j i).coef N) ≤ s.p 1)
    (offers : ∀ j i, (X j i).Offered h T (hc j i) F hn (hg j i)) :
    A.Data s T h :=
  Reset.history P (R.embedding P hf) (R.coordinates P hf) O (R.profile P A Y Q hm)
    R.net R.level (s.mono (by decide)) (mesh_bound R.tick) R.room.auxiliary pilot hN
    (Card.settings F) hL hord hk hd hl hK reference prices slabs primary
    (fun j i => (X j i).coef N) cost
    (fun j i => (X j i).test O loss hb hB (hs j.1) (grid j i) (hc j i) F hn (hg j i)
      hn' (offers j i))

end
end SFM.LiveProgress.Reset.Design
