module

public import SFM.PriceTransportBins

/-!
# Shifted meshes for the absolute price sampler

Use one normalized shift t in (0,1] at every level. The levels use
integer reciprocal meshes K. A score y in [1,2] is assigned the key
floor ((y - t) K). Adjacent dyadic levels are nested. The finite
common-phase distribution gives the same first moment as a continuous
shift for all requested scores and levels simultaneously.
-/

@[expose] public section
namespace SFM.PriceTransport.Mesh
open Finset SlabSlack Bins
open scoped Classical
noncomputable section

def key (y t : ℝ) (K : ℕ) : ℕ := ⌊(y-t)*K⌋₊

variable {x y t : ℝ} {K : ℕ}

theorem low (hx : 1 ≤ x) (ht : t ≤ 1) : (key x t K : ℝ) ≤ (x-t)*K :=
  Nat.floor_le (mul_nonneg (sub_nonneg.mpr (ht.trans hx)) (Nat.cast_nonneg _))

theorem high (x t : ℝ) (K : ℕ) : (x-t)*K < (key x t K : ℝ) + 1 :=
  Nat.lt_floor_add_one _

theorem key_le (hx : x ≤ 2) (ht : 0 ≤ t) : key x t K ≤ 2*K := by
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem key_mono (h : x ≤ y) (t : ℝ) (K : ℕ) : key x t K ≤ key y t K :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right (sub_le_sub_right h t) (Nat.cast_nonneg _))

theorem nested (hx : 1 ≤ x) (ht : t ≤ 1) : key x t (K*2) / 2 = key x t K := by
  have hl := low (K := K) hx ht
  have hL := low (K := K*2) hx ht
  have hu := high x t K
  have hU := high x t (K*2)
  push_cast at hL hU
  have h₁ : key x t (K*2) < 2 * key x t K + 2 := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    linarith
  have h₂ : 2 * key x t K ≤ key x t (K*2) := by
    apply Nat.le_floor
    push_cast
    linarith
  omega

theorem small (hx : 1 ≤ x) (hy : 1 ≤ y) (ht : t ≤ 1) (he : key x t K = key y t K) :
    |x-y| * K < 1 := by
  have lx := low (K := K) hx ht
  have ly := low (K := K) hy ht
  have ux := high x t K
  have uy := high y t K
  rw [he] at lx ux
  rw [← abs_of_nonneg (Nat.cast_nonneg K : (0 : ℝ) ≤ K), ← abs_mul, abs_lt]
  constructor <;> linarith

def boundary (K j : ℕ) : ℝ := ((j : ℝ)+1) / K

theorem key_test (hk : 0 < K) (hx : 1 ≤ x) (ht : t ≤ 1) (j : ℕ) :
    j < key x t K ↔ t ≤ x - boundary K j := by
  have h : (0 : ℝ) < K := by exact_mod_cast hk
  rw [le_sub_comm, boundary, div_le_iff₀ h]
  constructor
  · intro hj
    have hn : (j : ℝ) + 1 ≤ key x t K := by exact_mod_cast hj
    exact hn.trans (low hx ht)
  · intro hj
    apply Nat.le_floor
    simpa only [Nat.cast_succ] using hj

theorem key_sum (hx : x ≤ 2) (ht : 0 ≤ t) :
    (key x t K : ℝ) = ∑ j ∈ range (2*K), if j < key x t K then 1 else 0 := by
  have he : (range (2*K)).filter (· < key x t K) = range (key x t K) := by
    ext j
    simp only [mem_filter,mem_range]
    exact ⟨And.right, fun h => ⟨h.trans_le (key_le hx ht), h⟩⟩
  rw [sum_boole, he, card_range]

def offset (K : ℕ) := ∑ j ∈ range K, boundary K j

private theorem boundary_add (hk : 0 < K) (j : ℕ) :
    boundary K (K+j) = 1 + boundary K j := by
  have h : (0 : ℝ) < K := by exact_mod_cast hk
  unfold boundary
  push_cast
  field_simp
  ring

theorem sum_phase (hk : 0 < K) (hx : 1 ≤ x ∧ x ≤ 2) :
    (∑ j ∈ range (2*K), clip (x - boundary K j)) = K*x - offset K := by
  rw [two_mul, sum_range_add, ← sum_add_distrib]
  have hsum : (∑ j ∈ range K, (x - boundary K j)) = K*x - offset K := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rfl
  refine Eq.trans ?_ hsum
  apply sum_congr rfl
  intro j hj
  have h : (0 : ℝ) < K := by exact_mod_cast hk
  have hb : 0 ≤ boundary K j := by unfold boundary; positivity
  have he : boundary K j ≤ 1 := by
    rw [boundary, div_le_iff₀ h, one_mul]
    exact_mod_cast mem_range.mp hj
  rw [boundary_add hk, clip_diff, clip_diff,
    max_eq_right (show 0 ≤ x - boundary K j by linarith [hx.1]),
    max_eq_left (show x - (1 + boundary K j) - 1 ≤ 0 by linarith [hx.2]),
    show x - (1 + boundary K j) = x - boundary K j - 1 by ring]
  ring

structure Exact (μ : SlabSlack.Law ℝ) (x : ℝ) (K : ℕ) : Prop where
  range : ∀ t ∈ μ.support, 0 < t ∧ t ≤ 1
  moment : μ.mean (fun t => (key x t K : ℝ)) = K*x - offset K

variable {R : Finset ℝ}

theorem exact_of_points (ha : 0 ∈ R) (hb : 1 ∈ R) (hk : 0 < K) (hx : 1 ≤ x ∧ x ≤ 2)
    (hr : ∀ j < 2*K, clip (x - boundary K j) ∈ R) : Exact (phases R ha hb) x K := by
  refine ⟨fun _ ht => phase_range ht, ?_⟩
  let μ := phases R ha hb
  calc
    _ = ∑ t ∈ μ.support, μ.prob t *
        (∑ j ∈ range (2*K), if t ≤ x - boundary K j then 1 else 0) := by
      apply sum_congr rfl
      intro t ht
      have ht' := phase_range (show t ∈ (phases R ha hb).support from ht)
      dsimp only [μ]
      rw [key_sum hx.2 ht'.1.le]
      simp_rw [key_test hk hx.1 ht'.2]
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine Eq.trans ?_ (sum_phase hk hx)
      exact sum_congr rfl fun j hj => covered ha hb (hr j (mem_range.mp hj))

/-- Make one shared finite lottery for an entire multiscale family. -/
theorem common {J : Type*} [Fintype J] (y : J → ℝ) (K : J → ℕ)
    (hy : ∀ j, 1 ≤ y j ∧ y j ≤ 2) (hk : ∀ j, 0 < K j) :
    ∃ μ : SlabSlack.Law ℝ, (∀ t ∈ μ.support, 0 < t ∧ t ≤ 1) ∧
      ∀ j, Exact μ (y j) (K j) := by
  let R := insert (0 : ℝ) (insert 1 (univ.biUnion fun a =>
    (range (2*K a)).image (fun j => clip (y a - boundary (K a) j))))
  have ha : 0 ∈ R := by simp [R]
  have hb : 1 ∈ R := by simp [R]
  refine ⟨phases R ha hb, fun _ ht => phase_range ht,
    fun a => exact_of_points ha hb (hk a) (hy a) ?_⟩
  exact fun j hj => mem_insert_of_mem (mem_insert_of_mem
    (mem_biUnion.mpr ⟨a, mem_univ _, mem_image_of_mem _ (mem_range.mpr hj)⟩))

end
end SFM.PriceTransport.Mesh
