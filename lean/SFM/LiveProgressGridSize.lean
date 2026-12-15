module

public import SFM.LiveProgressSubdivisions
public import SFM.SparseBoardBuild

/-!
# Uniform radix and subdivision choices

A dyadic division rate between one half and one times the thirty-second
power of the overhead dominates every required grid. Its cost still
fits under the same one-step allowance as the full embedding.
-/

@[expose] public section
namespace SFM.InformationCost.Large
open LiveProgress LiveProgress.Reset Repair
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {n d : ℕ} {V ι κ : Type} [Fintype V] [Fintype ι] [Fintype κ]
  (h : Large s n)
include h

theorem split_rate :
    ∃ b : ℕ, Sparse.Subdivision s b ∧ (b:ℝ) ≤ (overhead n:ℝ)^32 ∧
      ∀ (V : Type) [Fintype V] (d : ℕ), Fintype.card V ≤ n+2 → Dyadic.Good s d →
        Design.divisions V n d ≤ b := by
  obtain ⟨b,hb,hl,hu⟩ := Sparse.subdivision_near s (one_le_pow₀ (overhead_real n) (n := 32))
    (h.cost _ (by decide))
  refine ⟨b,hb,hl,?_⟩
  intro V _ d hm hd
  linarith only [h.divisions_grid hm hd,hu]

theorem bit_bound (hi : Fintype.card ι ≤ n) :
    Radix.bits ι ≤ overhead n := by
  have h₁ := (Nat.log_le_clog 2 _).trans (Nat.clog_mono_right 2 hi)
  exact (Nat.add_le_add_right h₁ 1).trans (by simpa using h.clog (show 1 ≤ 64 by decide))

theorem remap_size (hi : Fintype.card ι ≤ n) :
    ((Radix.bits ι ^ 2 : ℕ) : ℝ) + 1 ≤ (overhead n : ℝ)^20 := by
  have hk := h.bit_bound hi
  have hb : 2 ≤ overhead n := (show 2 ≤ 2^20 by decide).trans (overhead_min n)
  have hs : 1 ≤ overhead n ^ 2 := Nat.one_le_pow _ _ (overhead_one n)
  have hu : Radix.bits ι ^ 2 + 1 ≤ overhead n ^ 20 := by
    calc
      _ ≤ overhead n ^ 2 + 1 := Nat.add_le_add_right (Nat.pow_le_pow_left hk _) _
      _ ≤ overhead n ^ 2 * 2 := by omega
      _ ≤ overhead n ^ 3 := by rw [pow_succ _ 2]; exact Nat.mul_le_mul_left _ hb
      _ ≤ _ := Nat.pow_le_pow_right (overhead_one n) (by decide)
  exact_mod_cast hu

theorem coordinate_size (hm : Fintype.card V ≤ n+2) (hd : Dyadic.Good s d)
    (he : Fintype.card (Design.Entries V κ n) ≤ overhead n ^ 16) :
    (Fintype.card (Design.Coordinates V κ n d) : ℝ) ≤ (overhead n : ℝ)^20 := by
  have hc : Fintype.card (Core V d) ≤ overhead n ^ 16 :=
    (h.cardinal hm hd).trans (Nat.pow_le_pow_right (overhead_one n) (by decide))
  have hb : 2 ≤ overhead n := (show 2 ≤ 2^20 by decide).trans (overhead_min n)
  unfold Design.Coordinates
  rw [Fintype.card_sum]
  have hx : Fintype.card (Core V d) + Fintype.card (Design.Entries V κ n) ≤ overhead n ^ 20 := by
    calc
      _ ≤ overhead n ^ 16 + overhead n ^ 16 := Nat.add_le_add hc he
      _ = overhead n ^ 16 * 2 := (mul_two _).symm
      _ ≤ overhead n ^ 17 := by rw [pow_succ _ 16]; exact Nat.mul_le_mul_left _ hb
      _ ≤ _ := Nat.pow_le_pow_right (overhead_one n) (by decide)
  exact_mod_cast hx

theorem embedding_factor (hm : Fintype.card V ≤ n+2) (hd : Dyadic.Good s d)
    (hi : Fintype.card ι ≤ n) (he : Fintype.card (Design.Entries V κ n) ≤ overhead n ^ 16) :
    Embedding.factor ι (Design.Coordinates V κ n d) (Design.Distortion V d) ≤ s.p 1 / 32 := by
  have hd' : 1 ≤ Design.Distortion V d :=
    (by norm_num : (1:ℝ) ≤ 8).trans (Sparse.distortion_ge _
      ((s.positive _).trans_le (h.room hm hd).slope_min) (slope_max _ _))
  have hb : (49152:ℝ) ≤ (overhead n:ℝ) := by
    exact_mod_cast (show 49152 ≤ 2^20 by decide).trans (overhead_min n)
  have hq := Embedding.factor_bound (one_le_pow₀ (overhead_real n)) (h.remap_size hi)
    hd' (h.sparse_distortion hm hd) (h.coordinate_size hm hd he)
  refine hq.trans ((le_div_iff₀ (by norm_num : (0:ℝ)<32)).mpr ?_)
  have hu := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ ((overhead n:ℝ)^20)^6 by positivity)
  rw [← pow_mul,← pow_succ'] at hu
  rw [← pow_mul]
  linarith only [hu.trans (h.cost _ (by decide))]

end
end SFM.InformationCost.Large
