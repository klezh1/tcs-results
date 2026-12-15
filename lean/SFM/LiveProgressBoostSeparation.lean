module

public import SFM.LiveProgressBoostGrid
public import SFM.SparseAssembly

/-!
# A separating list for the one-support metric

The primary coordinates suffice when the base distance is largest.
Otherwise the error caused by the auxiliary mesh is less than half
the distance being separated. The two cases give one witness
coordinate in the concatenated list.
-/

@[expose] public section
namespace SFM.LiveProgress.Boost
open Finset CenterUpdate
noncomputable section

variable {s : Budget.Scale} {m : ℕ} {δ : ℝ}

theorem distortion_le (hn : (Fintype.card (Sparse.Slot m) : ℝ) ≤ s.p 1) :
    distortion m ≤ s.p 1 := by
  have h : (1 : ℝ) ≤ Sparse.levels m := Nat.one_le_cast.mpr (Sparse.levels_pos m)
  rw [Sparse.slot_card, Nat.cast_mul, Nat.cast_pow] at hn
  unfold distortion
  norm_num at hn
  nlinarith only [hn, h, one_le_pow₀ h (n := 2)]

theorem twice_mesh (hn : (Fintype.card (Sparse.Slot m) : ℝ) ≤ s.p 1)
    (hδ : δ ≤ s.p (-96000000)) :
    2 * distortion m * δ ≤ s.p (-32000321) := by
  have hd : 0 ≤ distortion m := (by norm_num : (0 : ℝ) ≤ 4).trans (distortion_ge m)
  have ht := mul_le_mul_of_nonneg_left hδ hd
  have h := ht.trans (mul_le_mul_of_nonneg_right (distortion_le hn) (s.nn _))
  rw [s.mul] at h
  linarith only [h, s.step_le (show (1 : ℤ) + -96000000 < -32000321 by decide),
    s.nn (1 + -96000000)]

variable {χ J ι Z : Type*} [Fintype χ] {G : Geometry χ J}
  {key : J} {γ : ℝ} {w : Sparse.Slot (Fintype.card χ) → χ → ℝ}
  {p : χ → ℝ} {lift : ι ↪ χ} {c : ι → ℝ}

omit [Fintype χ] in
theorem base_floor (h : Sparse.Reset s G p lift c) (k : J) (i j : ι) (hij : i ≠ j) :
    s.p (-32000321) ≤ edge G.base p (lift i) (lift j) := by
  rw [h.base]
  exact (s.mono (by decide)).trans ((h.live k).floor i j hij)

def fields (lift : ι ↪ χ) (z : Z → ι → ℝ) (w : Sparse.Slot (Fintype.card χ) → χ → ℝ) :
    Z ⊕ Sparse.Slot (Fintype.card χ) → ι → ℝ
  | .inl a => z a
  | .inr k => w k ∘ lift

namespace Net
variable (P : Net G key γ δ w)
include P

theorem separates (h : Sparse.Reset s G p lift c)
    (hn : (Fintype.card (Sparse.Slot (Fintype.card χ)) : ℝ) ≤ s.p 1)
    (hδ : δ ≤ s.p (-96000000)) {z : Z → ι → ℝ}
    (hz : ∀ i j, ∃ k, edge G.base p (lift i) (lift j) ≤ 4 * |z k i - z k j|) (i j : ι) :
    ∃ k, plus G key p γ (lift i) (lift j) ≤
      2 * distortion (Fintype.card χ) *
        |fields lift z w k i - fields lift z w k j| := by
  let C := distortion (Fintype.card χ)
  have hC : 4 ≤ C := distortion_ge _
  unfold plus
  rcases le_or_gt (γ * M G key (lift i) (lift j)) (edge G.base p (lift i) (lift j))
    with he | he
  · obtain ⟨a, ha⟩ := hz i j
    rw [max_eq_left he]
    exact ⟨.inl a, ha.trans (mul_le_mul_of_nonneg_right
      (by change 4 ≤ 2 * C; linarith only [hC]) (abs_nonneg _))⟩
  · have hij : i ≠ j := by
      rintro rfl
      rw [(M_pseudo G key).self, mul_zero, (edge_pseudo G.base_pseudo p).self] at he
      exact lt_irrefl _ he
    obtain ⟨k, hk⟩ := P.lower (lift i) (lift j)
    have hm := (twice_mesh hn hδ).trans ((base_floor h key i j hij).trans he.le)
    rw [max_eq_right he.le]
    refine ⟨.inr k, ?_⟩
    simp only [fields, Function.comp_apply]
    linarith only [hk, hm]

theorem width_lip [Fintype J] (h : Sparse.Reset s G p lift c)
    (hb : s.p (-960000) ≤ G.factor key) (hγ : γ ≤ s.p (-14911999))
    (hδ : δ ≤ s.p (-96000000)) (k : Sparse.Slot (Fintype.card χ)) (i j : ι) :
    |w k (lift i) - w k (lift j)| ≤ s.p (-13760000) * G.metric p (lift i) (lift j) :=
  P.small_lip hb hγ hδ k (fun he => base_floor h key i j (fun ht => he (congrArg lift ht)))

end Net
end
end SFM.LiveProgress.Boost
