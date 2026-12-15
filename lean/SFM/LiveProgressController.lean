module

public import SFM.LiveProgressSparseLaunch
public import SFM.LiveProgressCase

/-!
# Sparse trials on the menu of a live controller

The retained normalization uses the same recorded ordinary experiment
as every price and primary test. Only the occupied strip masks are
charged before the test. No sparse sampler or positive gain is given
as input.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Slab LiveProgress PressureAssembly RelativeGain MeasuredSample RestrictionAudit
open LiveProgress.Reset SFM.LiveProgress.Frame CenterUpdate
open scoped Classical
noncomputable section

variable {n T d : ℕ} {s : Budget.Scale}
    {Ω β σ V κ I : Type} [Fintype Ω] [Fintype σ] [Fintype V] [Fintype κ]
    [DecidableEq V] [LinearOrder β] {J : Ground n → Type}
    (M : FiniteMenu.Global n) (x : Ω → {f : SetAt n → ℝ // IsSubmodular f})
    (B : Type) [Fintype B] (u : Node T Ω J) (hu : u.positive)
    {g : Ground n} (E : Epoch g Ω) (ha : E.admitted (u.rows hu) s)
    {H : Current s V Ω σ κ} {k : κ} (R : Design H k n d)
    (P : H.Active (Fin E.restriction.size)) {r : Fin E.restriction.size ↪ β}
    (C : Site.Reached (supported (u.rows hu) E.keep (E.retained_pos _ s ha))
      (fun a => (x a).val) M.target u.paid E.restriction P.layout)
    (U : C.site.Measurements r (Design.scale P k)) (Y : R.Plans P)
    (Q : Strips.Decisions U.frame Y) {b : ℝ}
    (X : ∀ j i, R.Tile P U.frame Y Q j i b)
    {f : I → U.frame.Card} (F : ∀ v, (f v).Entry) {N : ℕ}

structure Receipts : Prop where
  time : ((source T Ω J).now u).time ≤ T
  registered : ∃ e, ∀ a, E.keep a ↔ ∀ j, e ≤ j → j ≤ ((source T Ω J).now u).time →
    ¬ ((source T Ω J).now u).fresh j a
  stable : E.Stable (fun a => designated (x a).val) (u.rows hu) s
  complete : ∀ v ∈ RestrictionAudit.complete P.layout E.restriction.labels, v ∈ u.paid
  windows : n^2 + 1 ≤ M.bound
  depth : 2 ^ (2 * Nat.clog 2 (n^2) + 3) ≤ M.bound
  paid : R.Paid P Y E.restriction.labels u.paid

theorem offer_tiles (D : Receipts M x u hu E R P Y)
    (h : U.frame.Positive)
    (hc : ∀ j i, (X j i).Listed f)
    (hn : Fintype.card (Fin E.restriction.size) ≤ N) (hg : ∀ j i, (X j i).g ≤ N)
    (j : Design.Entries V κ n) (i : R.Groups j) :
    (X j i).Offered h (testsAt M x B s u hu) (hc j i) F hn (hg j i) := by
  intro hv
  exact offer_sparse M x B u hu E ha C U ((X j i).layout h (hc j i) F hn (hg j i) hv)
    R.size D.time D.registered D.stable D.complete D.windows
    ((Sparse.Parity.Plan.series_limit (R.sheets.limit j.1) j.2.1 i.1).trans D.depth)
    (X j i).sides (D.paid j i)

variable [Fintype I]

theorem current_data (D : Receipts M x u hu E R P Y) (h : U.frame.Positive)
    (O : P.OnRows U.frame)
    (hf : Embedding.factor P.Index (Design.Coordinates V κ n d) (Design.Distortion V d)
      ≤ s.p 1 / 32)
    (hm : ∀ o ∈ U.frame.ν.support, U.frame.B o = R.total P U.frame Y Q o)
    (hp : U.frame.PaidTerms M (fun a => (x a).val) u.paid)
    (pilot : U.frame.PilotCap s (R.both P)) (hN : (U.frame.N : ℝ) ≤ s.p 160001)
    {L K : ℝ} (hL : 4 + 2 * (Fintype.card (Design.Entries V κ n) : ℝ) ≤ L)
    (hord : ∀ v, ∀ o ∈ U.frame.ν.support, (F v).setting.μ.mean (fun j =>
      SlabSlack.orderLoss (U.frame.V o) ((F v).setting.b o j)) ≤ L * U.frame.B o)
    (hk : 9 ≤ K) (hd : (Nat.clog 2 (Fintype.card P.Index) : ℝ) + 1 ≤ K)
    (hl : L ≤ K) (hK : 128 * K ^ 3 ≤ s.p 1)
    (reference : U.frame.reference.PriceTests s (testsAt M x B s u hu) h)
    (prices : ∀ v, (F v).setting.PriceTests s (testsAt M x B s u hu) h)
    (slabs : U.frame.SlabTest s (testsAt M x B s u hu))
    (primary : U.frame.Primary s (testsAt M x B s u hu) h (Card.settings F)
      (U.frame.integral (R.base P)))
    (loss : Design.gap V n ≤ s.p 1)
    (hb : Design.divisions V n d ≤ b) (hB : b ≤ s.p 1)
    (hs : ∀ a, H.G.factor a ^ 2 * ((H.G.outside a)ᶜ.card : ℝ) ≤ s.p (-16))
    (hc : ∀ j i, (X j i).Listed f)
    (hg : ∀ j i, (X j i).g ≤ N) (hn' : s.n ≤ N)
    (cost : (∑ j, ∑ i, (X j i).coef N) ≤ s.p 1) :
    U.frame.Data s (testsAt M x B s u hu) h := by
  have hn : Fintype.card (Fin E.restriction.size) ≤ N := by
    rw [Fintype.card_fin]
    rw [R.size] at hn'
    exact E.restriction.size_le.trans (by exact_mod_cast hn')
  have hM : 3 ≤ M.bound :=
    (le_trans (by decide : 3 ≤ 32) (probe_size R.size)).trans M.ground_le
  exact R.history P U.frame Y Q X F O hf hm pilot hN hL hord hk hd hl hK
    reference prices slabs primary loss hb hB hs
    (R.grids P Y U Q hm hp hM D.windows D.depth D.paid) hc hn hg hn' cost
    (offer_tiles M x B u hu E ha R P C U Y Q X F D h hc hn hg)

end
end SFM.Prior.Control
