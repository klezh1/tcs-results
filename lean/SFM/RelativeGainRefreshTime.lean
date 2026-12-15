module
public import SFM.RelativeGainRefreshFee

/-!
# A fixed-length cache purchase fits in the public horizon

The slot count is at most the second scale factor and each slot
contains at most the current number of labels. This suffices for a
coarse bound on all purchases, including the first use of credit.
-/

@[expose] public section
namespace SFM.Prior.Control.Refresh
open Finset Budget RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι B : Type} [Fintype ι] [Fintype B]
    {s : Scale} {G : Grid s n} {C : Ground n → Type}
    {A : Task T ι (File s G ι C)} {π : Input n ι} {M : FiniteMenu.Global n}
    {u : Desk T G ι C} {g : Ground n}

variable (π : Input n ι) (b t : ℕ) (ν : Resample.Law ι) (E : Epoch g ι)
    (f : File s G ι C g)

private theorem scale_le {a : ℤ} (ha : a ≤ 32000000)
    (hs : s.n = n) : s.p a ≤ n :=
  (s.mono ha).trans_eq (s.unit.trans hs)

theorem install_cap (ho : f.registers.frozen.Open (target π)) :
    f.registers.installed (target π) b t ν E ≤ ((n:ℝ)^3) := by
  have hn := ho.hn
  let S := univ.filter fun w : MemoryAt.Position G g => G.radius w.1 ≤ s.p (-960000)
  have hi : Fintype.card (Index g.size) ≤ n+2 := by
    rw [EpochCounts.Ground.card]
    exact Nat.add_le_add_right g.size_le _
  have hk : (S.card:ℝ) ≤ n :=
    (Nat.cast_le.mpr (card_le_univ _)).trans
      ((EpochCounts.slots_le (D := G) hn hi ho.poly).trans (scale_le (by decide) ho.scale))
  have hz : Fintype.card (Index g.size) ≤ n^2 := hi.trans (by nlinarith)
  calc
    _ ≤ ∑ _w ∈ S, ((n:ℝ)^2) := by
      unfold Registers.installed MemoryAt.installed
      refine sum_le_sum (fun w _ => ?_)
      split
      · exact sq_nonneg _
      · rw [← Nat.cast_pow]
        exact Nat.cast_le.mpr ((card_le_univ _).trans hz)
    _ = (S.card:ℝ) * n^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (n:ℝ) * n^2 := mul_le_mul_of_nonneg_right hk (sq_nonneg _)
    _ = _ := by rw [mul_comm,← pow_succ]

theorem width (ho : f.registers.frozen.Open (target π)) {q : ℕ}
    (hq : (q:ℝ) ≤ fee π b t ν E f + reserved f) : q+2 ≤ n^50 := by
  have hn := ho.hn
  have h1 : s.p 1 ≤ n := scale_le (by decide) ho.scale
  have h2 : s.p 24277718 ≤ n := scale_le (by decide) ho.scale
  have h3 : s.p 31999936 ≤ n := scale_le (by decide) ho.scale
  have hi : s.p 1 * f.registers.installed (target π) b t ν E ≤ (n:ℝ)^4 :=
    ((mul_le_mul_of_nonneg_left (install_cap π b t ν E f ho) (s.nn 1)).trans
      (mul_le_mul_of_nonneg_right h1 (pow_nonneg (Nat.cast_nonneg n) _))).trans_eq
        (by rw [mul_comm,← pow_succ])
  have hb : s.p 1 * s.p 24277718 * f.registers.price (target π) b t ν E ≤ (n:ℝ)^2 := by
    have he : f.registers.price (target π) b t ν E ≤ 1 := by
      unfold Registers.price
      split <;> simp
    exact (mul_le_of_le_one_right (mul_nonneg (s.nn _) (s.nn _)) he).trans
      ((mul_le_mul h1 h2 (s.nn _) (Nat.cast_nonneg _)).trans_eq (pow_two _).symm)
  have hr : reserved f ≤ (n:ℝ)^2 := by
    unfold reserved
    split
    · have hh : 1/2 * s.p 1 ≤ (n:ℝ) :=
        (mul_le_of_le_one_left (s.nn _) (by norm_num)).trans h1
      exact (mul_le_mul hh h3 (s.nn _) (Nat.cast_nonneg _)).trans_eq (pow_two _).symm
    · exact sq_nonneg _
  have ha : q ≤ n^4 + n^2 + n^2 := by
    exact_mod_cast hq.trans (add_le_add (add_le_add hi hb) hr)
  have h₁ : n^2 ≤ n^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₂ : 4 ≤ n^2 := by nlinarith
  calc
    q+2 ≤ 4*n^4 := by omega
    _ ≤ n^2*n^4 := Nat.mul_le_mul_right _ h₂
    _ ≤ n^50 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)

end
end SFM.Prior.Control.Refresh
