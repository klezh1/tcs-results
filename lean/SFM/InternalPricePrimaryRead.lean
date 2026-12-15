module

public import SFM.InternalPricePrimaryTrial

/-!
# The actual affine comparison on a sampled primary cell
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot
open Widths InternalPrice InformationCost FiniteMenu FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (v : Direction (Fintype.card V) d) {j : ℤ}
  (x : Region (width v) j P.layout.q) (hA : 0 < A) (t : ℝ × Fin (phases d))
  (hs : Fintype.card α ≤ n) (proj : Finset α → Addr n)
  (h : Large s n) (hm : Fintype.card V ≤ n+2) (hu : (A:ℝ) ≤ s.p 65)
  {G : Global n} {pool : List (Instruction α P.Index)}

include h hm hu in
theorem primary_keys :
    ((R.primaryScene P v x hA t).keys.length:ℝ) ≤ s.p 67 :=
  h.reserve_price.keys _ ((h.sparse_ties hm R.tick).trans (pool_covers n (by decide)))
    ((FilterPilot.ratio v A).trans_le hu)

include h hm hu in
theorem primary_read (u : Schedule.Fits pool G)
    (ha : (R.primary_design P v x hA t hs).acts.Sublist pool) :
    let S := R.primaryScene P v x hA t
    let l := block P.layout (width v) j
    let T := R.primary_design P v x hA t hs
    ∃ reads : List (Addr n), reads.length ≤ Install.invoice (S.positions l) S.keys.length ∧
      ∀ q : List (Addr n), reads ⊆ q →
        ∀ τ : Instruction α P.Index → ℝ, (∀ J ∈ pool, J.physical P.layout.A proj (τ J) ⊆ q) →
          Nonempty (T.Measured (prior P.layout (width v) j) proj G q τ) := by
  intro S l T
  have hp : S.positions l ≤ n := (S.positions_le l).trans (R.primary_segment P v x hA t hs).size
  have hk : S.keys.length ≤ n := Nat.cast_le.mp ((R.primary_keys P v x hA t h hm hu).trans
    ((s.mono (show (67:ℤ) ≤ 32000000 by decide)).trans_eq (s.unit.trans R.size)))
  have hn := h.two
  have hm' : S.positions l * (S.keys.length+1) ≤ G.bound := by
    refine le_trans ?_ (u.sized.finite_power (show 3 ≤ 64 by decide) (by omega))
    rw [pow_succ',sq]
    exact Nat.mul_le_mul hp (by nlinarith only [hk,hn])
  have hd : 2^d ≤ G.bound :=
    (h.dyadic R.tick).trans (u.sized.finite_power (by decide) (by omega))
  exact T.read_count _ proj (R.primary_ordered P v x hA t)
    (R.primary_small P v x hA t) hm' hd hd (R.primary_period v u.sized) u ha

end
end SFM.LiveProgress.Reset.Design
