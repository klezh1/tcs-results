module
public import SFM.SparseBoardDesign

/-!
# One transport list and one boost per live center

These data are independent of the support, shift, and mask pair. The
coarse estimate lets the pilot bypass common masks in large windows.
-/

@[expose] public section
namespace SFM
open Finset CenterUpdate
noncomputable section
namespace Sparse

structure Payment {ι Z : Type} (s : Budget.Scale) (n : ℕ) (D : ι → ι → ℝ)
    (q : ι → ℝ) (z : Z → ι → ℝ) (C : ℝ) : Prop where
  size : s.n = n
  metric : Layers.IsPseudometric D
  distinct : ∀ i j, i ≠ j → s.p (-32000320) ≤ D i j
  lip : ∀ i j, |q i - q j| ≤ 16 * D i j
  coarse : ∀ i j, D i j ≤ s.p (-14911999) + |q i - q j|/16
  one : 1 ≤ C
  small : C ≤ s.p 1
  separates : ∀ i j, ∃ k, D i j ≤ C * |z k i - z k j|

theorem Payment.bounded {ι Z : Type} {s : Budget.Scale} {n : ℕ} {D : ι → ι → ℝ}
    {q : ι → ℝ} {z : Z → ι → ℝ} {C : ℝ}
    (P : Payment s n D q z C) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (i j : ι) :
    D i j ≤ 1 := by
  have h : |q i - q j| ≤ 1 :=
    abs_le.mpr (by constructor <;> linarith only [hq i,hq j])
  linarith only [P.coarse i j,h,s.small (show (-14911999:ℤ) < 0 by decide)]

end Sparse

namespace LiveProgress.Reset.Design

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)

theorem payment (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1) :
    Sparse.Payment s n (boosted P k (s.p (-14912000))) P.layout.q (R.both P)
      (2 * Boost.distortion (Fintype.card V)) := by
  have hm := Boost.pseudo H.G k H.q (s.nn (-14912000))
  have hf := boost_floor P k (s.p (-14912000))
  refine ⟨R.size,⟨fun i => hm.self (lift P i),
    fun i j => hm.symm (lift P i) (lift P j),
    fun i j w => hm.triangle (lift P i) (lift P j) (lift P w)⟩,hf.distinct,hf.center,?_,
    by linarith only [Boost.distortion_ge (Fintype.card V)],hc,
    R.net.separates (install P) R.room.auxiliary (mesh_bound R.tick) (R.separates P)⟩
  exact ((install P).live k).boost_coarse (fun _ => H.coeff.hi _)
    (fun i j => (Sparse.boost_cap (key := k) (install P)
      (s.mono (show (-14912000 : ℤ) ≤ -14911999 by decide)) i j).2)

end LiveProgress.Reset.Design
end
end SFM
