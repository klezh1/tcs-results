module

public import SFM.CenterUpdate

/-!
# Comparing metric records to their original data

Compare the two geometries at the same exterior sets. At short distances
a second comparison allows arbitrary changes to all small supports.
-/

@[expose] public section
namespace SFM.CenterUpdate

open Finset Layers
open scoped Classical

noncomputable section
variable {α ι : Type*}

namespace Geometry

variable (G H : Geometry α ι) {C A : ℝ} {x y : α → ℝ}

theorem depth_compare (hC : 0 ≤ C) (k : ι) (i : α)
    (he : H.outside k ⊆ G.outside k)
    (h : ∀ j ∈ H.outside k, edge (G.scaled k) x i j ≤ C * edge (H.scaled k) y i j + A) :
    G.depth x k i ≤ C * H.depth y k i + A := by
  obtain ⟨u, hu, hh⟩ := exists_mem_eq_inf' (H.available k) (edge (H.scaled k) y i)
  have hc := mul_le_mul_of_nonneg_left hh.ge hC
  exact (G.depth_le x k i (he hu)).trans ((h u hu).trans (add_le_add_left hc _))

/-- The same estimate for each direct, exterior and base edge suffices.
Every depth comparison uses the minimizer for the *new* record. -/
theorem piece_compare (hC : 0 ≤ C) (ha : 0 ≤ A) (k : ι) (i j : α)
    (he : H.outside k ⊆ G.outside k)
    (h : ∀ u v, edge (G.scaled k) x u v ≤ C * edge (H.scaled k) y u v + A) :
    G.piece x i j (some k) ≤ C * H.piece y i j (some k) + 2 * A := by
  simp only [piece, shortcut]
  rcases min_choice (edge (H.scaled k) y i j) (H.depth y k i + H.depth y k j)
    with hh | hh <;> rw [hh]
  · exact (min_le_left _ _).trans (by linarith only [h i j, ha])
  · refine (min_le_right _ _).trans ?_
    have hd (l : α) := G.depth_compare H hC k l he (fun v _ => h l v)
    linarith only [hd i, hd j]

variable [Fintype ι]

theorem metric_compare (hC : 0 ≤ C) (ha : 0 ≤ A)
    (he : ∀ k, H.outside k ⊆ G.outside k)
    (hb : ∀ i j, edge G.base x i j ≤ C * edge H.base y i j + A)
    (h : ∀ k i j, edge (G.scaled k) x i j ≤ C * edge (H.scaled k) y i j + A)
    (i j : α) : G.metric x i j ≤ C * H.metric y i j + 2 * A := by
  refine sup'_le _ _ ?_
  rintro (_|k) _
  · refine (hb i j).trans (add_le_add
      (mul_le_mul_of_nonneg_left (H.base_le _ _ _) hC) (by linarith only [ha]))
  · exact (G.piece_compare H hC ha k i j (he k) (h k)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (H.piece_le y i j (some k)) hC) _)

/-- A single frozen-to-birth comparison. The coefficient bound eight
covers all nominal scales in the paper. -/
theorem birth_compare {R : ℝ} (hR : 0 ≤ R) (hC : 1 ≤ C)
    (he : ∀ k, H.outside k ⊆ G.outside k)
    (hb : ∀ i j, G.base i j ≤ C * H.base i j + 8 * R)
    (hr : ∀ i j, G.raw i j ≤ C * H.raw i j + R)
    (hf : G.factor = H.factor) (hf' : ∀ k, G.factor k ≤ 8)
    (hx : ∀ i, |x i - y i| ≤ 3 * R)
    (i j : α) : G.metric x i j ≤ C * H.metric y i j + 18 * R := by
  have hh {D D' : α → α → ℝ} (h : ∀ u v, D u v ≤ C * D' u v + 8 * R)
      (u v : α) : edge D x u v ≤ C * edge D' y u v + 9 * R := by
    have h₀ := (abs_le.mp (edge_lip D hx u v)).2
    have h₁ := mul_le_mul_of_nonneg_right hC (abs_nonneg (y u - y v))
    unfold edge at *
    linarith only [h₀, h u v, hR, h₁]
  have hs (k : ι) (u v : α) : G.scaled k u v ≤ C * H.scaled k u v + 8 * R := by
    unfold scaled
    rw [← hf]
    linarith only [mul_le_mul_of_nonneg_left (hr u v) (G.factor_nonneg k),
      mul_le_mul_of_nonneg_right (hf' k) hR]
  exact (G.metric_compare H (zero_le_one.trans hC) (by positivity) he (hh hb)
    (fun k => hh (hs k)) i j).trans_eq (by ring)

/-- A new low-support installation is free to change all its exterior
minimizers. On short pairs both its old and new values are dominated by
the unchanged base. Larger supports only have to persist. -/
theorem stable_short {b : ℝ} (hbase : G.base = H.base) (hraw : G.raw = H.raw)
    (hf : G.factor = H.factor) (he : ∀ k, b < G.factor k → G.outside k = H.outside k)
    (x : α → ℝ) {i j : α} (h : b * G.raw i j ≤ G.base i j) :
    G.metric x i j ≤ H.metric x i j := by
  refine sup'_le _ _ ?_
  rintro (_|k) _
  · rw [piece, hbase]
    exact H.base_le x i j
  by_cases hk : G.factor k ≤ b
  · have h₁ := (mul_le_mul_of_nonneg_right hk (G.raw_pseudo.nonneg i j)).trans h
    rw [piece, shortcut]
    refine (min_le_left _ _).trans (le_trans ?_ (H.base_le x i j))
    rw [← hbase]
    exact add_le_add_left h₁ _
  · have hs : G.scaled k = H.scaled k := by funext a c; rw [scaled, scaled, hraw, hf]
    have hd (l : α) : G.depth x k l = H.depth x k l := by
      unfold depth
      simp only [hs, he k (not_le.mp hk)]
    rw [piece, hs, show G.depth x k = H.depth x k from funext hd]
    exact H.piece_le x i j (some k)

end Geometry

namespace Snapshot

variable (P : Snapshot α) {G : Geometry α ι} [Fintype ι] {ε : ℝ} {c : α → ℝ}

/-- A retained probability at an endpoint forces that exact coordinate,
even if it was allowed to move. -/
theorem Correct.pinned {P : Snapshot α} (h : P.Correct G ε c) (he : 0 ≤ ε)
    (he' : ε < 16) (i : α) (hi : P.retained i = 0 ∨ P.retained i = 1) :
    c i = P.retained i := by
  have hh : radius (c i) ≤ |P.retained i - c i| / 16 := by
    unfold radius
    rcases hi with hi | hi
    · rw [hi, zero_sub, abs_neg, abs_of_nonneg (h.range i).1]
      exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    · rw [hi, abs_of_nonneg (sub_nonneg.mpr (h.range i).2)]
      exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  by_contra hn
  have h₁ := mul_lt_mul_of_pos_right he' (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn)))
  linarith only [h₁, h.endpoint i, mul_le_mul_of_nonneg_left hh he]

theorem Correct.identified {P : Snapshot α} (h : P.Correct G ε c) (he : 0 ≤ ε)
    (he' : ε < 16) {i j : α} (hp : P.retained i = P.retained j)
    (hb : G.base i j = 0) (hr : G.raw i j = 0) : c i = c j := by
  have h₁ := (h.pair i j).trans (mul_le_mul_of_nonneg_left
    ((min_le_left _ _).trans_eq (G.metric_zero_pair c hb hr)) he)
  rw [hp, sub_sub_sub_cancel_left, abs_sub_comm] at h₁
  by_contra hn
  linarith only [h₁, mul_lt_mul_of_pos_right he' (abs_pos.mpr (sub_ne_zero.mpr hn))]

theorem Correct.direct {P : Snapshot α} (h : P.Correct G ε c) (he : 0 ≤ ε) (i j : α) :
    |(P.retained i - c i) - (P.retained j - c j)| ≤ ε * G.metric c i j :=
  (h.pair i j).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) he)

/-- Convert individual and pair estimates into the capped inequality. -/
theorem correct_of_direct (ht : P.Trial c)
    (hr : ∀ i, |P.retained i - c i| ≤ ε * radius (c i))
    (hp : ∀ i j, |(P.retained i - c i) - (P.retained j - c j)| ≤ ε * G.metric c i j) :
    P.Correct G ε c := by
  refine ⟨ht, hr, fun i j => ?_⟩
  unfold Geometry.capped shortcut
  rcases min_choice (G.metric c i j) (radius (c i) + radius (c j)) with h | h <;> rw [h]
  · exact hp i j
  · rw [mul_add]
    exact (abs_sub _ _).trans (add_le_add (hr i) (hr j))

end Snapshot
end
end SFM.CenterUpdate
