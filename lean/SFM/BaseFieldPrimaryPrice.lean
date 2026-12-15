module

public import SFM.FilterPrimaryBill
public import SFM.SparseProgramRate
import Mathlib.Tactic.Positivity

/-!
# The measured inequality for a primary ordering

The augmented field list uses the same common rate as the sparse
comparisons. Squaring the mesh ratio in the score pays for all pairs
of runs at a merge, without a parallel scheduling requirement.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (v : Direction (Fintype.card V) d) {j : ℤ}
  (x : Region (width v) j P.layout.q) (hA : 0 < A) (t : ℝ × Fin (phases d))
  (h : Large s n) (hm : Fintype.card V ≤ n+2)

include h hm in
theorem primary_sized :
    Scene.Sized (R.primaryScene P v x hA t).mainWitness (Sparse.SceneScale.depth n)
      ((overhead n:ℝ)^7) := by
  have ho : (overhead n:ℝ) ≤ (overhead n:ℝ)^7 :=
    le_self_pow₀ (overhead_real n) (by decide)
  have hD : (Sparse.SceneScale.depth n:ℝ) ≤ (overhead n:ℝ)^7 :=
    (Nat.cast_le.mpr ((Nat.le_succ _).trans (h.clog (by decide)))).trans ho
  have hC : 2 * Boost.distortion (Fintype.card V) ≤ (overhead n:ℝ)^7 := by
    rw [Boost.distortion,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)*16 ≤ 2^20)
      (Nat.cast_nonneg _)).trans ((by exact_mod_cast h.levels_scaled hm :
        (2:ℝ)^20 * Sparse.levels (Fintype.card V) ≤ overhead n).trans ho)
  have hz : Slots.mult (Augmented V d) ≤ (overhead n:ℝ)^7 := by
    unfold Slots.mult
    exact_mod_cast h.sparse_ties hm R.tick
  exact ⟨(overhead_real n).trans ho,hD,hD,
    (Nat.cast_le.mpr (h.levels (m:=n) (by omega))).trans ho,hz,hz,hC,hC⟩

include h hm in
theorem primary_price (hs : Fintype.card α ≤ n)
    {T : (R.primaryScene P v x hA t).Design (block P.layout (width v) j)}
    (hb : T.Built (R.primaryScene P v x hA t).mainWitness (prior P.layout (width v) j))
    {f : Finset α → ℝ} (hf : IsSubmodular f) {phase : Instruction α P.Index → ℝ}
    (ht : T.good f phase) :
    T.M f (prior P.layout (width v) j) phase + T.L f phase / (A : ℝ)^2 ≤
      sparseRate n * R.primaryBill P v x A f t := by
  let U := R.primaryScene P v x hA t
  have hseg := R.primary_segment P v x hA t hs
  have hd : Nat.clog 2 (U.positions (block P.layout (width v) j)) ≤ Sparse.SceneScale.depth n :=
    Nat.clog_mono_right _ (((U.positions_le _).trans hseg.size).trans
      (Nat.le_self_pow (show 5 ≠ 0 by decide) n))
  have hm' : 1 ≤ (A:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hA)
  have hk : (U.h / U.u)^2 ≤ (A:ℝ)^2 := (congrArg (·^2) (FilterPilot.ratio v A)).le
  have he := hb.quality hseg (R.primary_ordered P v x hA t) hf ht hd hm' (U.keys_squared hk)
  have hv := mul_le_mul_of_nonneg_left (R.primary_bill P v x hA t hf)
    (Scene.factor_nn U.mainWitness (Sparse.SceneScale.depth n))
  have rate : 16 * Slots.mult (Augmented V d) *
      Scene.factor U.mainWitness (Sparse.SceneScale.depth n) ≤ sparseRate n :=
    (R.primary_sized P v x hA t h hm).value_le
  exact (he.trans hv).trans ((by ring : _ = (16 * Slots.mult (Augmented V d) *
    Scene.factor U.mainWitness (Sparse.SceneScale.depth n)) * R.primaryBill P v x A f t).le.trans
      (mul_le_mul_of_nonneg_right rate (R.primary_bill_nn P v x hA hf t)))

end
end SFM.LiveProgress.Reset.Design
