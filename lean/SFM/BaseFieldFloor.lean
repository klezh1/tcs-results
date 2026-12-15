module

public import SFM.BaseFieldFit
import Mathlib.Tactic.Positivity

/-!
# A fixed floor for every transport radius

The padded quotient distance dominates the actual distance between
any two atoms in distinct tiles. Thus the off-diagonal lower bound
survives even for very fine meshes. Keeping twice the larger of the
representative error and half the desired floor gives rational radii
above the floor without changing the quotient metric.
-/

@[expose] public section
noncomputable section
namespace SFM.PriceTransport
open Finset

variable {X ι : Type} [Fintype X] [DecidableEq X] {M : X → X → ℝ}
    {m : ℕ} {F : ℝ}

/-- Board radii may be chosen rational while staying above the
prescribed separation threshold. -/
theorem fixed_floor_board (tile : ι → X) (hg : Anchor.Geometry univ M)
    (hF : 0 < F) (hm : 0 < m)
    (hmax : ∀ i j, M i j ≤ 2^m * F) (hmin : ∀ i j, i ≠ j → 2 * F ≤ M i j) :
    ∃ g : Fields X M m, (∀ t, (g.pilot tile t).Rational) ∧
      ∀ t n, n < (g.pilot tile t).len → 2 * F ≤ (g.pilot tile t).radius n := by
  have hpow : 0 < (2:ℝ)^m := by positivity
  have hb : 2^m * F < 2^m * (2 * F) :=
    mul_lt_mul_of_pos_left (by linarith only [hF]) hpow
  obtain ⟨H,hlo,hhi⟩ := exists_rat_btwn hb
  have hh := (mul_pos hpow hF).trans hlo
  have ht (i j : X) : M i j ≤ (H : ℝ) := (hmax _ _).trans hlo.le
  have hf (i j : X) (hij : i ≠ j) : (H : ℝ) / 2^m ≤ M i j := by
    refine le_trans ?_ (hmin i j hij)
    rw [div_le_iff₀ hpow,mul_comm]
    exact hhi.le
  obtain ⟨g,hg'⟩ := construct_exact hg hm hh ht hf
  refine ⟨g,?_,?_⟩
  · intro t n hn'
    let a := (Board.number.symm (show Fin (Board.total (Sparse.Slot (Fintype.card X)) m
      (bins (Fintype.card X))) from ⟨n,hn'⟩)).1
    refine ⟨H / 2 ^ a.val, ?_⟩
    change (if h : n < Board.total _ _ _ then g.height (Board.number.symm ⟨n,h⟩).1 else 1) = _
    change n < Board.total (Sparse.Slot (Fintype.card X)) m (bins (Fintype.card X)) at hn'
    rw [dite_eq_left hn', hg']
    simp only [a, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
  · intro t n hn'
    obtain ⟨a,ha⟩ := Board.number.surjective (show Fin (Board.total
      (Sparse.Slot (Fintype.card X)) m (bins (Fintype.card X))) from ⟨n,hn'⟩)
    have ha' : (Board.number a).val = n := congrArg Fin.val ha
    rw [← ha',Board.radius_number,hg',le_div_iff₀ (by positivity)]
    have hp : (2:ℝ)^(a.1.val+1) ≤ 2^m :=
      pow_le_pow_right₀ (by norm_num) a.1.isLt
    rw [pow_succ] at hp
    linarith only [mul_le_mul_of_nonneg_right hp hF.le,hlo]

end SFM.PriceTransport

namespace SFM.BaseField.Slots.RunTiles
open Finset PriceTransport Layers

variable {J : Type*} {ι B X : Type} [DecidableEq X] [Fintype X] {L R : List ι}
    {s : ι → B} {σ : B → J} (T : RunTiles L R s σ X)
    {D : B → B → ℝ} {E d₀ : ℝ}

omit [Fintype X] in
/-- A separation bound on the actual atoms suffices. Arbitrary
representatives witnessing the right slot signatures are allowed. -/
theorem padded_floor (hD : IsPseudometric D)
    (herr : ∀ x ∈ L ++ R, D (s x) (T.rep (T.r x)) ≤ E)
    (hsep : ∀ x ∈ L ++ R, ∀ y ∈ L ++ R, x ≠ y → d₀ ≤ D (s x) (s y))
    (i j : X) (hij : i ≠ j) : 2 * max E (d₀/2) ≤ T.padded D E i j := by
  obtain ⟨x,hx,rfl⟩ := T.onto i
  obtain ⟨y,hy,rfl⟩ := T.onto j
  have hxy : x ≠ y := fun h ↦ hij (congrArg T.r h)
  have ht := hD.triangle (s x) (T.rep (T.r x)) (s y)
  have ht' := hD.triangle (T.rep (T.r x)) (T.rep (T.r y)) (s y)
  rw [hD.symm (T.rep (T.r y)) (s y)] at ht'
  rw [padded,ite_eq_right hij,mul_max_of_nonneg _ _ zero_le_two]
  exact max_le (le_add_of_nonneg_left (hD.nonneg _ _))
    (by linarith only [ht,ht',herr x hx,herr y hy,hsep _ hx _ hy hxy])

theorem floor_board (hn : L ++ R ≠ []) (hD : IsPseudometric D) (he : 0 < E)
    (herr : ∀ x ∈ L ++ R, D (s x) (T.rep (T.r x)) ≤ E)
    (hsep : ∀ x ∈ L ++ R, ∀ y ∈ L ++ R, x ≠ y → d₀ ≤ D (s x) (s y))
    {m : ℕ} (hm : 0 < m) (hmax : ∀ i j, D i j + 2 * E ≤ 2^m * max E (d₀/2)) :
    ∃ g : Fields X (T.padded D E) m,
      (∀ t, (g.pilot T.r t).Rational) ∧
      (∀ t n, n < (g.pilot T.r t).len → d₀ ≤ (g.pilot T.r t).radius n) ∧
      ∀ t, 0 < t ∧ t ≤ 1 →
        (g.pilot T.r t).FitsOn (L ++ R) (fun i j ↦ D (s i) (s j)) ∧
        PriceTransport.Path.Separates (g.pilot T.r t).mask (L ++ R) T.r
          (g.pilot T.r t).len := by
  obtain ⟨g,hg,hr⟩ := fixed_floor_board T.r (T.geometry hn hD he.le)
    (he.trans_le (le_max_left _ _)) hm (fun i j ↦ (T.padded_le hD he.le i j).trans (hmax _ _))
    (T.padded_floor hD herr hsep)
  have hs : d₀ ≤ 2 * max E (d₀/2) := by linarith only [le_max_right E (d₀/2)]
  have ht : 2 * E ≤ 2 * max E (d₀/2) := mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two
  exact ⟨g,hg,fun t n h ↦ hs.trans (hr t n h),
    fun v hv ↦ ⟨T.fits_on hD herr g hv (fun n h ↦ ht.trans (hr v n h)),g.separates T.r v hv _⟩⟩

theorem signature_floor_board {Z : Type} {N : ℕ} {a b u C : ℝ} {q : B → ℝ}
    {z : Z → B → ℝ} (U : RunTiles L R s (signature N b u q z) X)
    (t : Tracks N a b u q z)
    (hn : L ++ R ≠ []) (hD : IsPseudometric D) (hc : 1 ≤ C)
    (hd : ∀ i j, ∃ w, D i j ≤ C * |z w i - z w j|)
    (hsep : ∀ x ∈ L ++ R, ∀ y ∈ L ++ R, x ≠ y → d₀ ≤ D (s x) (s y))
    {m : ℕ} (hm : 0 < m)
    (hmax : ∀ i j, D i j + 2 * (C * u) ≤ 2^m * max (C * u) (d₀/2)) :
    ∃ g : Fields X (U.padded D (C * u)) m,
      (∀ v, (g.pilot U.r v).Rational) ∧
      (∀ v n, n < (g.pilot U.r v).len → d₀ ≤ (g.pilot U.r v).radius n) ∧
      ∀ v, 0 < v ∧ v ≤ 1 →
        (g.pilot U.r v).FitsOn (L ++ R) (fun i j ↦ D (s i) (s j)) ∧
        PriceTransport.Path.Separates (g.pilot U.r v).mask (L ++ R) U.r
          (g.pilot U.r v).len := by
  have hp := mul_pos (zero_lt_one.trans_le hc) t.positive
  have herr (x : ι) (hx : x ∈ L ++ R) : D (s x) (U.rep (U.r x)) ≤ C * u :=
    t.tile (zero_le_one.trans hc) hd _ _ (U.agree x hx).symm
  exact U.floor_board hn hD hp herr hsep hm hmax

end SFM.BaseField.Slots.RunTiles
end

