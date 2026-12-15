module

public import SFM.PriceTransportRun
public import SFM.InformationCostLarge

/-!
# Fixed powers of the logarithmic overhead

The calibration uses 305 logarithmic rounds, giving slack both for
the final mesh and for a union bound over installed bins. The constants
in the scalar cap are independent of the requested distance and the
observed value ratios.
-/

@[expose] public section
namespace SFM.PriceTransport.Threshold
open Finset MeasuredSample InformationCost Repair Repair.Phases.Scores
open MeasuredSample.Mesh MeasuredSample.Mesh.Bin
open scoped Classical
noncomputable section

abbrev levels (n : ℕ) := Sparse.levels (2*n)
abbrev rounds (n : ℕ) := 305 * levels n
abbrev depth (n : ℕ) := Nat.clog 2 (n^2)
def allowance (n : ℕ) := (overhead n : ℝ)^256

variable {n : ℕ} {s : Budget.Scale} {ι α Z : Type} [Fintype ι] [Fintype α] [Fintype Z]

theorem positive (n : ℕ) : 0 < levels n := Sparse.levels_pos _

theorem long (n : ℕ) : 2*n < 2 ^ levels n := by
  rw [levels,Sparse.levels,pow_succ]
  have hu := Nat.le_pow_clog (by decide : 1 < 2) (2*n)
  have hv : 0 < 2^Nat.clog 2 (2*n) := pow_pos (by decide) _
  omega

theorem shallow (n : ℕ) : depth n ≤ 2 * levels n := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left n (by decide : 0 < 2)).trans (long n).le) _

theorem rate (h : Large s n) (hc : Fintype.card ι ≤ n) :
    Rate ι (2*n) (levels n) (rounds n) 300 := by
  refine ⟨by have := h.hn; omega, long n, positive n, by norm_num, ?_⟩
  unfold rounds
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) (levels n)]

theorem calibrations (n : ℕ) : (levels n : ℝ) * 300 ≤ rounds n := by
  unfold rounds
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) (levels n)]

theorem overhead_min (n : ℕ) : 1048576 ≤ (overhead n : ℝ) := by
  have hu : 1 ≤ (Sparse.levels (2*n) : ℝ) := Nat.one_le_cast.mpr (positive n)
  unfold overhead
  push_cast
  linarith

structure Cost (n : ℕ) (x : ℝ) (d : ℕ) : Prop where
  nn : 0 ≤ x
  le : x ≤ (overhead n : ℝ)^d

namespace Cost

variable {x y : ℝ} {d e : ℕ}

theorem c (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1048576) :
    Cost n x 1 := ⟨hx, by rw [pow_one]; exact hu.trans (overhead_min n)⟩

theorem mul (hx : Cost n x d) (hy : Cost n y e) : Cost n (x*y) (d+e) :=
  ⟨mul_nonneg hx.nn hy.nn, (mul_le_mul hx.le hy.le hy.nn (by positivity)).trans_eq
    (pow_add _ _ _).symm⟩

theorem square (hx : Cost n x d) : Cost n (x^2) (d+d) := by
  rw [sq]
  exact hx.mul hx

theorem up (hx : Cost n x d) (hu : d ≤ e) : Cost n x e :=
  ⟨hx.nn, hx.le.trans (pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 1048576).trans
    (overhead_min n)) hu)⟩

theorem add (hx : Cost n x d) (hy : Cost n y e) : Cost n (x+y) (max d e+1) := by
  refine ⟨add_nonneg hx.nn hy.nn, ?_⟩
  rw [pow_succ]
  refine (add_le_add (hx.up (le_max_left d e)).le (hy.up (le_max_right d e)).le).trans ?_
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left ((by norm_num : (2:ℝ) ≤ 1048576).trans (overhead_min n))
    (by positivity)

theorem maximum (hx : Cost n x d) (hy : Cost n y e) : Cost n (max x y) (max d e) :=
  ⟨hx.nn.trans (le_max_left _ _), max_le (hx.up (le_max_left d e)).le
    (hy.up (le_max_right d e)).le⟩

theorem one (n : ℕ) : Cost n 1 1 := c n (by norm_num) (by norm_num)
theorem two (n : ℕ) : Cost n 2 1 := c n (by norm_num) (by norm_num)
theorem four (n : ℕ) : Cost n 4 1 := c n (by norm_num) (by norm_num)

theorem logs (n : ℕ) : Cost n (levels n) 1 := by
  refine ⟨by positivity,?_⟩
  rw [pow_one]
  exact Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^20))

theorem mesh (n : ℕ) : Cost n (depth n) 2 := by
  refine ⟨by positivity, (Nat.cast_le.mpr (shallow n)).trans ?_⟩
  push_cast
  exact ((two n).mul (logs n)).le

theorem trials (n : ℕ) : Cost n (rounds n) 2 := by
  unfold rounds
  push_cast
  exact (c n (x := 305) (by norm_num) (by norm_num)).mul (logs n)

theorem fields (hz : Fintype.card Z ≤ (overhead n)^32) :
    Cost n (Fintype.card Z) 32 := ⟨by positivity, by exact_mod_cast hz⟩

theorem signed (hz : Fintype.card Z ≤ (overhead n)^32) :
    Cost n (Fintype.card (Signs Z)) 34 := by
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_bool]
  push_cast
  exact ((two n).mul (fields hz)).add (one n)

theorem count (hz : Fintype.card Z ≤ (overhead n)^32) :
    Cost n (Rows.cardinal Z) 34 := by
  unfold Rows.cardinal
  push_cast
  exact ((fields hz).mul (c n (by norm_num) (by norm_num))).add (one n)

theorem depth' (h : Large s n) (ha : Fintype.card α ≤ n) :
    Cost n (MeasuredSample.Mesh.depth α) 1 :=
  ⟨by positivity,(Nat.cast_le.mpr (rate h ha).depth_le).trans (logs n).le⟩

theorem width (h : Large s n) (ha : Fintype.card α ≤ n) :
    Cost n (logFactor α) 3 :=
  ⟨by unfold logFactor; positivity,
    (rate h ha).width_le.trans (((two n).mul (logs n)).add (one n)).le⟩

theorem tie (h : Large s n) (ha : Fintype.card α ≤ n) :
    Cost n (Tie.inflation α) 6 :=
  ((two n).mul (depth' h ha)).mul ((four n).mul (width h ha))

theorem block (n : ℕ) : Cost n (Bucket.blockFactor (levels n)) 5 := by
  have hc := logs n
  exact ((c n (x := 1024) (by norm_num) (by norm_num)).mul hc.square).add
    ((four n).mul (((c n (x := 64) (by norm_num) (by norm_num)).mul hc).add (two n)))

theorem inflation (n : ℕ) : Cost n (Bin.inflation (levels n) (rounds n)) 12 :=
  (((c n (x := 512) (by norm_num) (by norm_num)).mul (logs n)).mul (trials n).square).mul
    ((c n (x := 100) (by norm_num) (by norm_num)).mul (block n))

theorem lut (hz : Fintype.card Z ≤ (overhead n)^32) :
    Cost n (maxFactor (levels n) (rounds n) (Rows.cardinal Z)) 54 := by
  let w := ((two n).mul (logs n)).add (one n)
  exact (((inflation n).mul ((two n).add ((count hz).mul ((four n).mul
    ((four n).mul w))))).add ((two n).mul ((count hz).mul (((two n).mul
      (logs n)).mul ((four n).mul w))))).add (two n)

end Cost

theorem multiplier (h : Large s n) (ha : Fintype.card α ≤ n)
    (hz : Fintype.card Z ≤ (overhead n)^32) :
    Model.multiplier α Z (levels n) (rounds n) ≤ allowance n :=
  ((((Cost.lut hz).add (Cost.one n)).mul
    (((Cost.two n).mul (Cost.tie h ha)).add (Cost.one n))).up (show _ ≤ 256 by decide)).le

theorem mesh (n : ℕ) : (depth n:ℝ) + 1 ≤ allowance n :=
  (((Cost.mesh n).add (Cost.one n)).up (show _ ≤ 256 by decide)).le

theorem mesh_le {N : ℕ} (hN : N ≤ depth n) : (N:ℝ) + 1 ≤ allowance n :=
  (add_le_add_left (Nat.cast_le.mpr hN) _).trans (mesh n)

theorem fields (hz : Fintype.card Z ≤ (overhead n)^32) :
    (Fintype.card (Signs Z) : ℝ) ≤ allowance n :=
  ((Cost.signed hz).up (show _ ≤ 256 by decide)).le

theorem allowance_one (n : ℕ) : 1 ≤ allowance n :=
  ((Cost.one n).up (show _ ≤ 256 by decide)).le

theorem allowance_small (h : Large s n) : 128 * allowance n ^ 5 ≤ s.p 1 := by
  have hK : Cost n (allowance n) 256 := ⟨by unfold allowance; positivity,le_rfl⟩
  have hv : Cost n (128 * allowance n ^ 5) (1 + 256*5) :=
    (Cost.c n (by norm_num) (by norm_num)).mul
      ⟨pow_nonneg hK.nn _,by rw [pow_mul]; exact le_rfl⟩
  exact hv.le.trans (h.cost _ (by decide))

end
end SFM.PriceTransport.Threshold
