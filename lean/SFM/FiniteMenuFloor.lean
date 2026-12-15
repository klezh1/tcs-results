module

public import SFM.BaseFieldFloor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A finite stock of board radii

Round the public scale F upwards to the nearest multiple of 1/n³.
The complete dyadic board is then determined in height by an
integer between one and n⁴. The cuts still have arbitrary public
labels and do not contribute any new scalar coefficients.
-/

@[expose] public section
noncomputable section
namespace SFM.PriceTransport
open Finset

variable {X ι : Type} [Fintype X] [DecidableEq X] {M : X → X → ℝ}
    {m n : ℕ} {F : ℝ}

theorem stock_height (hn : 0 < n) (hlo : 1 / (n:ℝ)^3 ≤ F) (hhi : F ≤ (n:ℝ)) :
    ∃ k : ℕ, k ≤ n^4 ∧ F ≤ (k:ℝ)/(n:ℝ)^3 ∧ (k:ℝ)/(n:ℝ)^3 ≤ 2*F := by
  let k := ⌈F * (n:ℝ)^3⌉₊
  have hn' : 0 < (n:ℝ)^3 := by positivity
  have hge := (div_le_iff₀ hn').mp hlo
  have hle : F * (n:ℝ)^3 ≤ ((n^4:ℕ):ℝ) := by
    push_cast
    rw [show (n:ℝ)^4 = n * (n:ℝ)^3 by ring]
    exact mul_le_mul_of_nonneg_right hhi hn'.le
  refine ⟨k,Nat.ceil_le.mpr hle,(le_div_iff₀ hn').mpr (Nat.le_ceil _),?_⟩
  rw [div_le_iff₀ hn']
  have hlt : (k:ℝ) < F * (n:ℝ)^3 + 1 :=
    Nat.ceil_lt_add_one (zero_le_one.trans hge)
  linarith only [hlt,hge]

/-- Pin every radius to the public finite stock. -/
theorem stock_floor_board (tile : ι → X) (hg : Anchor.Geometry univ M)
    (hn : 0 < n) (hlo : 1 / (n:ℝ)^3 ≤ F) (hhi : F ≤ (n:ℝ))
    (hm : 0 < m) (hmax : ∀ i j, M i j ≤ 2^m * F)
    (hmin : ∀ i j, i ≠ j → 2 * F ≤ M i j) :
    ∃ g : Fields X M m,
      (∃ k : ℕ, k ≤ n^4 ∧ ∀ i, i ≤ m → g.height i = 2^(m-i) * (k:ℝ) / (n:ℝ)^3) ∧
      (∀ t, (g.pilot tile t).Rational) ∧
      ∀ t j, j < (g.pilot tile t).len → 2 * F ≤ (g.pilot tile t).radius j := by
  obtain ⟨k,hk,hl,hr⟩ := stock_height hn hlo hhi
  have hp : 0 < F := lt_of_lt_of_le (by positivity) hlo
  let H : ℝ := 2^m * ((k:ℝ) / (n:ℝ)^3)
  have hh : 0 < H := mul_pos (by positivity) (hp.trans_le hl)
  have ht (i j : X) : M i j ≤ H :=
    (hmax _ _).trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have hf (i j : X) (hij : i ≠ j) : H / 2^m ≤ M i j := by
    rw [div_le_iff₀ (by positivity),mul_comm (M i j)]
    exact mul_le_mul_of_nonneg_left (hr.trans (hmin i j hij)) (by positivity)
  obtain ⟨g,hg'⟩ := construct_exact hg hm hh ht hf
  have hs (i : ℕ) (hi : i ≤ m) : g.height i = 2^(m-i) * (k:ℝ) / (n:ℝ)^3 := by
    rw [hg',div_eq_iff (by positivity)]
    unfold H
    rw [show (2:ℝ)^m = 2^(m-i) * 2^i by rw [← pow_add,Nat.sub_add_cancel hi]]
    ring
  refine ⟨g,⟨k,hk,hs⟩,?_,?_⟩
  · intro t j hj
    obtain ⟨a,ha⟩ := Board.number.surjective (show Fin (Board.total
      (Sparse.Slot (Fintype.card X)) m (bins (Fintype.card X))) from ⟨j,hj⟩)
    have ha' : (Board.number a).val = j := congrArg Fin.val ha
    refine ⟨2^(m-a.1.val) * (k:ℚ) / (n:ℚ)^3,?_⟩
    rw [← ha',Board.radius_number,hs _ a.1.isLt.le]
    push_cast
    rfl
  · intro t j hj
    obtain ⟨a,ha⟩ := Board.number.surjective (show Fin (Board.total
      (Sparse.Slot (Fintype.card X)) m (bins (Fintype.card X))) from ⟨j,hj⟩)
    have ha' : (Board.number a).val = j := congrArg Fin.val ha
    rw [← ha',Board.radius_number,hs _ a.1.isLt.le,mul_div_assoc]
    have htwo : (2:ℝ) ≤ 2^(m-a.1.val) := by
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
        (show 1 ≤ m-a.1.val by omega)
    exact mul_le_mul htwo hl hp.le (by positivity)

end SFM.PriceTransport

namespace SFM.BaseField.Slots.RunTiles
open Finset PriceTransport Layers

variable {ι B X Z : Type} [DecidableEq X] [Fintype X] {L R : List ι}
    {s : ι → B} {D : B → B → ℝ} {d₀ : ℝ}
    {N m n : ℕ} {a b u C : ℝ} {q : B → ℝ} {z : Z → B → ℝ}

/-- Actual lifted pilot on a finite public radius menu. -/
theorem signature_stock_board (U : RunTiles L R s (signature N b u q z) X)
    (t : Tracks N a b u q z)
    (hn : L ++ R ≠ []) (hD : IsPseudometric D) (hc : 1 ≤ C)
    (hd : ∀ i j, ∃ w, D i j ≤ C * |z w i - z w j|)
    (hsep : ∀ x ∈ L ++ R, ∀ y ∈ L ++ R, x ≠ y → d₀ ≤ D (s x) (s y))
    (hn' : 0 < n) (hlo : 1 / (n:ℝ)^3 ≤ max (C*u) (d₀/2))
    (hhi : max (C*u) (d₀/2) ≤ (n:ℝ))
    (hm : 0 < m) (hmax : ∀ i j, D i j + 2 * (C * u) ≤ 2^m * max (C * u) (d₀/2)) :
    ∃ g : Fields X (U.padded D (C * u)) m,
      (∃ k : ℕ, k ≤ n^4 ∧ ∀ i, i ≤ m → g.height i = 2^(m-i) * (k:ℝ) / (n:ℝ)^3) ∧
      (∀ v, (g.pilot U.r v).Rational) ∧
      (∀ v j, j < (g.pilot U.r v).len → d₀ ≤ (g.pilot U.r v).radius j) ∧
      ∀ v, 0 < v ∧ v ≤ 1 →
        (g.pilot U.r v).FitsOn (L ++ R) (fun i j ↦ D (s i) (s j)) ∧
        PriceTransport.Path.Separates (g.pilot U.r v).mask (L ++ R) U.r
          (g.pilot U.r v).len := by
  have hp := mul_pos (zero_lt_one.trans_le hc) t.positive
  have herr (x : ι) (hx : x ∈ L ++ R) : D (s x) (U.rep (U.r x)) ≤ C * u :=
    t.tile (zero_le_one.trans hc) hd _ _ (U.agree x hx).symm
  obtain ⟨g,hz,hg,hr⟩ := stock_floor_board U.r (U.geometry hn hD hp.le)
    hn' hlo hhi hm (fun i j ↦ (U.padded_le hD hp.le i j).trans (hmax _ _))
    (U.padded_floor hD herr hsep)
  have hs : d₀ ≤ 2 * max (C*u) (d₀/2) := by linarith only [le_max_right (C*u) (d₀/2)]
  have ht : 2 * (C*u) ≤ 2 * max (C*u) (d₀/2) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two
  exact ⟨g,hz,hg,fun t n h ↦ hs.trans (hr t n h),
    fun v hv ↦ ⟨U.fits_on hD herr g hv (fun n h ↦ ht.trans (hr v n h)),g.separates U.r v hv _⟩⟩

end SFM.BaseField.Slots.RunTiles

end

