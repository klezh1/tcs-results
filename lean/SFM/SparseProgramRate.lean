module
public import SFM.SparseMaskSize
public import SFM.SparseProgramScore

/-!
# A common coefficient for comparing physical scores

Each row has its own local labels but all use the same measured and
masked lists. The factor below is independent of the sampling outcome.
-/

@[expose] public section
namespace SFM.InformationCost
open Budget Repair Sparse LiveProgress LiveProgress.Reset.Design BaseField
open scoped Classical
noncomputable section

def sparseRate (n : ℕ) := (2:ℝ)^52 * ((overhead n : ℝ)^7)^14

theorem sparseRate_nn (n : ℕ) : 0 ≤ sparseRate n :=
  mul_nonneg (by norm_num) (pow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _)

namespace Large
variable {V ι α : Type} [Fintype V] [Fintype ι] [DecidableEq α]
  {s : Budget.Scale} {n d : ℕ} (h : Large s n)
  (hm : Fintype.card V ≤ n+2) (hi : Fintype.card ι ≤ n) (hd : Dyadic.Good s d)
  {R u : ℝ} {D : ι → ι → ℝ} {q : ι → ℝ} {A : ι → Finset α}
  {pre : Finset α} {l : List ι}
  (J : Board.Job (Fresh V n) (Stored V d) s n R u
    (2*Boost.distortion (Fintype.card V)) D q A pre l)

include h hm hi hd in
theorem sparse_sized : Scene.Sized J.W (SceneScale.depth n) ((overhead n:ℝ)^7) := by
  have ho : (overhead n:ℝ) ≤ (overhead n:ℝ)^7 :=
    le_self_pow₀ (overhead_real n) (by decide)
  have hD : (SceneScale.depth n:ℝ) ≤ (overhead n:ℝ)^7 :=
    (Nat.cast_le.mpr ((Nat.le_succ _).trans (h.clog (by decide)))).trans ho
  have hC : 2 * Boost.distortion (Fintype.card V) ≤ (overhead n:ℝ)^7 := by
    rw [Boost.distortion,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)*16 ≤ 2^20)
      (Nat.cast_nonneg _)).trans ((by exact_mod_cast h.levels_scaled hm :
        (2:ℝ)^20 * Sparse.levels (Fintype.card V) ≤ overhead n).trans ho)
  refine ⟨(overhead_real n).trans ho,hD,by rw [J.depth]; exact hD,?_,?_,?_,
    J.distortion.le.trans hC,J.common.le.trans hC⟩
  · rw [J.size]
    exact (Nat.cast_le.mpr (h.levels (m:=n) (by omega))).trans ho
  · unfold Slots.mult
    exact_mod_cast h.sparse_fields hm hi hd
  · unfold Slots.mult
    exact_mod_cast h.sparse_ties hm hd

include h hm hi hd in
theorem sparse_rate :
    16 * Slots.mult (Board.Fields ι (Fresh V n) (Stored V d)) *
      Scene.factor J.W (SceneScale.depth n) ≤ sparseRate n :=
  (h.sparse_sized hm hi hd J).value_le

end Large
end
end SFM.InformationCost

