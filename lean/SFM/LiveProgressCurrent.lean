module

public import SFM.LiveProgressMeasured
public import SFM.CenterUpdateFrame

/-!
# Local progress at a retained center

The probe law fixes the actual retained means. The upper geometry comes
from the center and the measured cost is the shortcut of the one-support
metric. In particular, both the measured scale and the transport slack
use the same dummy distances.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab SlabSlack CenterUpdate
open scoped Classical
noncomputable section

variable {V Ω σ κ α β E : Type} [Fintype V] [Fintype Ω] [Fintype κ]
  {s : Budget.Scale} {H : Current s V Ω σ κ}
  [Fintype α] [DecidableEq α] (P : H.Active α)
  {Z U I : Type} {J : I → Type} {F : U → Type} {W : ∀ i, F i → Type}
  {key : κ} {γ δ : ℝ} {w : Sparse.Slot (Fintype.card V) → V → ℝ}

namespace Reset

theorem fields_eq (z : Z → P.Index → ℝ) (w : Sparse.Slot (Fintype.card V) → V → ℝ) :
    Boost.fields (lift P) z w = Sum.elim z (fun k => w k ∘ lift P) := by
  funext k
  cases k <;> rfl

variable [Fintype Z] [Nonempty Z] [Fintype U] [Fintype σ] [LinearOrder β]
  {r : α ↪ β} (emb : Embedding P.metric (Z ⊕ U) (32 * s.p (-1)))

theorem geometry (t : Slab.Scale P.Index) (hw : t.w = s.p (-31999680))
    (hg : t.g₀ = s.p (-32000704)) (hk : t.κ = s.p (-1025))
    {p : α → ℝ} (h : p = P.retained) :
    let G := P.for_means hw hg hk emb h
    G.C = 8 ∧ G.η = 32 * s.p (-1) := by
  subst p
  exact ⟨rfl, rfl⟩

variable [Fintype I] [DecidableEq Z] [DecidableEq U]
  [∀ i, Fintype (F i)] [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
  {z : Z → P.Index → ℝ} {v : U → P.Index → ℝ}
  {A : Frame P.layout r (boost_floor P key γ).scale Ω}
  {B : ∀ i j, A.Windows (W i j)} {height : ∀ i, F i → ℝ}
  {b : ∀ i j, W i j → Ω → ℝ} {h : A.Positive} {T : Tests E}

theorem history (he : emb.fields = Sum.elim z v) (R : P.OnRows A)
    (profile : A.Profile z v B height b)
    (aux : Boost.Net H.G key γ δ w)
    (hb : s.p (-960000) ≤ H.G.factor key) (hγ : γ ≤ s.p (-14911999))
    (hδ : δ ≤ s.p (-96000000))
    (hn : (Fintype.card (Sparse.Slot (Fintype.card V)) : ℝ) ≤ s.p 1)
    (pilot : A.PilotCap s (Boost.fields (lift P) z w))
    (hN : (A.N : ℝ) ≤ s.p 160001)
    (S : ∀ i, A.Setting (J i)) {L K : ℝ}
    (hL : 4 + 2 * (Fintype.card U : ℝ) ≤ L)
    (hord : ∀ i, ∀ o ∈ A.ν.support,
      (S i).μ.mean (fun j => orderLoss (A.V o) ((S i).b o j)) ≤ L * A.B o)
    (hk : 9 ≤ K) (hd : (Nat.clog 2 (Fintype.card P.Index) : ℝ) + 1 ≤ K)
    (hl : L ≤ K) (hK : 128 * K ^ 3 ≤ s.p 1)
    (reference : A.reference.PriceTests s T h) (prices : ∀ i, (S i).PriceTests s T h)
    (slabs : A.SlabTest s T) (primary : A.Primary s T h S (A.integral z))
    (coef : ∀ i, F i → ℝ) (hc : (∑ i, ∑ j, coef i j) ≤ s.p 1)
    (trials : ∀ i j, (B i j).SparseTest s T h S (height i j) (coef i j)) :
    A.Data s T h := by
  let t := (boost_floor P key γ).scale
  have hw : t.w = s.p (-31999680) := rfl
  have hg : t.g₀ = s.p (-32000704) := rfl
  have hκ : t.κ = s.p (-1025) := rfl
  let G := P.for_means hw hg hκ emb R.means
  obtain ⟨hm, hcost, hf, _, _, _, hdepth⟩ := P.for_means_fields hw hg hκ emb R.means
  obtain ⟨hC,hη⟩ := geometry P emb t hw hg hκ R.means
  rw [fields_eq] at pilot
  refine profile.history S G (hf.trans he) ?_ (fun k => w k ∘ lift P)
    ?_ hn ?_ (s.mono (show (-1025 : ℤ) ≤ -1024 by decide)) pilot
    (P.sizes hw hg hκ emb A R hN) hL hord (show 1 ≤ K by linarith only [hk])
    ?_ ?_ hl hK reference prices slabs primary coef hc trials
  · intro i j
    dsimp only [G]
    rw [hcost]
    exact cost_le P hb hγ i j
  · intro k i j
    dsimp only [G]
    rw [hm]
    exact aux.width_lip (install P) hb hγ hδ k i j
  · dsimp only [G]
    rw [hη]
    linarith only [s.nn (-1)]
  · dsimp only [G]
    rwa [hdepth]
  · dsimp only [G]
    rw [hC]
    linarith only [hk]

end Reset
end
end SFM.LiveProgress
