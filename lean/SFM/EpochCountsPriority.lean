module

public import SFM.EpochCountsReadGrid
public import SFM.SparseBoardBuild
public import SFM.InformationCostLargePool

/-!
# Finite numerators for the priority scan

The priority is an integer multiple of the sparse pitch. The pitch
denominator uses the dyadic spatial scale and the subdivision exponent.
The tally includes only the finitely many masks in the scene.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave Runs Slots
open scoped Classical
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    (R : Scene α ι B Z) (l : List ι)
open InformationCost FiniteMenu Repair

private theorem priority_integer {n h a c m t : ℕ} (hn : 32 ≤ n)
    (hh : h ≤ n^3) (ha : a ≤ n) (hc : c ≤ 3) (hm : m ≤ n)
    (ht : t ≤ m * 2 * (24*n^2*a)) :
    h * (8 * m * a * c + t) ≤ n^10 := by
  have hm₁ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hm) ha) hc
  have hm₂ := Nat.mul_le_mul (Nat.mul_le_mul_right 2 hm) (Nat.mul_le_mul_left (24*n^2) ha)
  have ha₁ : 8*n*n*3 ≤ n^3 := by
    calc
      _ = 24*n^2 := by ring
      _ ≤ n*n^2 := Nat.mul_le_mul_right _ (by omega)
      _ = n^3 := by ring
  have ha₂ : n*2*(24*n^2*n) ≤ n^6 := by
    calc
      _ = 48*n^4 := by ring
      _ ≤ n^2*n^4 := Nat.mul_le_mul_right _ ((by decide : 48 ≤ 32^2).trans
        (Nat.pow_le_pow_left hn 2))
      _ = n^6 := by rw [← pow_add]
  refine (Nat.mul_le_mul hh (Nat.add_le_add (hm₁.trans ha₁) (ht.trans
    (hm₂.trans ha₂)))).trans ?_
  have h₁ : n^3 ≤ n^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₂ := Nat.mul_le_mul_right (n^6) (show 2 ≤ n by omega)
  rw [two_mul,← pow_succ'] at h₂
  exact (Nat.mul_le_mul_left _ ((Nat.add_le_add_right h₁ _).trans h₂)).trans_eq
    (pow_add n 3 7).symm

theorem priority_small {s : Budget.Scale} {n d b k j : ℕ} (h : Large s n)
    (S : Sparse.Subdivision s b) (hj : b = 2^j) (hd : Dyadic.Good s d)
    (hN : R.N = 24*n^2*b) (hr : R.h = 4*(k:ℝ)*Dyadic.unit d) (hh : R.h ≤ 8)
    (hu : R.u = R.h/b) (hz : Fintype.card Z ≤ InformationCost.pool n) :
    Small (d+j) (n^10) (R.Y ∘ R.label) l := by
  have hg : Fintype.card Z ≤ n :=
    hz.trans (Nat.cast_le.mp (h.pool_cost.trans
      ((s.mono (show (1:ℤ) ≤ 32000000 by decide)).trans_eq (s.unit.trans h.actual))))
  have hk : 4*k ≤ n^3 := by
    have hc : 4*k ≤ 8*Dyadic.size d := by
      rw [hr,Dyadic.unit,mul_one_div,div_le_iff₀ (Nat.cast_pos.mpr (Dyadic.size_pos _))] at hh
      exact_mod_cast hh
    rw [pow_succ']
    exact hc.trans (Nat.mul_le_mul (by have := h.hn; omega) (h.dyadic hd))
  intro i _
  let y := R.label i
  let t := tally R.N R.b R.u R.q R.z y
  have ht : t ≤ Fintype.card Z * 2 * (24*n^2*b) := by
    have he : t ≤ Fintype.card ((Z × Bool) × Fin R.N) :=
      (card_filter_le _ _).trans (card_univ.le)
    simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,hN] using he
  have hp := priority_integer h.hn hk (S.bound h.actual) (category_bound R.F R.G y) hg ht
  refine ⟨((4*k*(8 * Fintype.card Z * b * category R.F R.G y + t) : ℕ) : ℤ),?_,?_⟩
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast hp
  · change 8 * mult Z * R.h * category R.F R.G y + R.u * t = _
    rw [mult,hu,hr,Dyadic.unit,Dyadic.size,pow_add]
    push_cast
    rw [← show (b:ℝ) = 2^j by exact_mod_cast hj]
    have hb : 0 < (b:ℝ) := Nat.cast_pos.mpr S.positive
    field_simp

theorem priority_menu {s : Budget.Scale} {n d b k : ℕ} {G : Global n}
    (h : Large s n) (hg : G.Sized) (S : Sparse.Subdivision s b) (hd : Dyadic.Good s d)
    (hN : R.N = 24*n^2*b) (hr : R.h = 4*(k:ℝ)*Dyadic.unit d) (hh : R.h ≤ 8)
    (hu : R.u = R.h/b) (hz : Fintype.card Z ≤ InformationCost.pool n) :
    ∃ d' N', Small d' N' (R.Y ∘ R.label) l ∧ 2^d' ≤ G.bound ∧ N' ≤ G.bound := by
  obtain ⟨j,hj⟩ := S.dyadic
  have hn : 0 < n := by have := h.two; omega
  refine ⟨d+j,n^10,R.priority_small l h S hj hd hN hr hh hu hz,?_,
    hg.finite_power (by decide) hn⟩
  rw [pow_add,← hj]
  exact (Nat.mul_le_mul (h.dyadic hd) (S.bound h.actual)).trans
    ((pow_succ n 2).symm.le.trans (hg.finite_power (by decide) hn))

end
end SFM.BaseField.Scene
