module

public import SFM.CenterUpdateLocal

/-!
# Angular perturbations of the quotient metric

Moving the competitor in an exterior minimum costs a full slab width
only inside a surviving treated interval. A large support places every
interior endpoint among the marks. Such an endpoint is far from the
interval, so on these edges the perturbation is absorbed multiplicatively.
-/

@[expose] public section
namespace SFM.CenterUpdate
open Finset Budget
open scoped Classical
noncomputable section

variable {α σ ι : Type*} {x c q : α → ℝ} {w g R ζ : ℝ} {Z : Finset α}

structure Rounding (ζ : ℝ) where
  toReal : ℝ → ℝ
  range : ∀ y, 0 ≤ y → y ≤ 1 → 0 ≤ toReal y ∧ toReal y ≤ 1
  close : ∀ y, 0 ≤ y → y ≤ 1 → |toReal y - y| ≤ ζ
  mono : Monotone toReal

namespace Slabs
variable (B : Slabs σ x w g) (A : Rounding ζ)

theorem angle_range (h : Positions x Z R c) (i : α) :
    0 ≤ B.angle Z R c A.toReal i ∧ B.angle Z R c A.toReal i ≤ 1 :=
  A.range _ (B.score_range h i).1 (B.score_range h i).2

theorem angle_single (h : Positions x Z R c) {i : α} (hi : B.tag Z R i = none) :
    |B.angle Z R c A.toReal i - c i| ≤ ζ := by
  rw [angle,B.score_none hi]
  exact A.close _ (h.range i).1 (h.range i).2

theorem angle_mid (h : Positions x Z R c) {i : α} {z : σ} (hi : B.holds Z R i z) :
    |B.angle Z R c A.toReal i - B.mid z| ≤ ζ := by
  have hh := B.score_range h i
  rw [B.score_some hi] at hh
  rw [angle,B.score_some hi]
  exact A.close _ hh.1 hh.2

theorem angle_all (h : Positions x Z R c) (hR : w ≤ R) (hζ : ζ ≤ w) (i : α) :
    |c i - B.angle Z R c A.toReal i| ≤ 2*w := by
  rw [abs_sub_comm]
  linarith only [B.angle_near (B.width.le.trans hR) h A.close i,hζ]

theorem away_mark (h : Positions x Z R c) (hR : w ≤ R) (hζ : ζ ≤ w) {i j : α} {z : σ}
    (hi : i ∈ Z) (hj : B.holds Z R j z) :
    13*R ≤ |B.angle Z R c A.toReal i - B.angle Z R c A.toReal j| := by
  have hc : 17*R ≤ |c i-c j| := by
    rw [h.fixed _ (B.unmarked (B.width.le.trans hR) hj)]
    rcases hj.2 i hi with ht | ht
    · linarith only [neg_le_abs (c i-x j), (abs_le.mp (h.nearby i)).2,ht,hj.1.1]
    · linarith only [le_abs_self (c i-x j), (abs_le.mp (h.nearby i)).1,ht,hj.1.2]
  have hi' := B.angle_all A h hR hζ i
  have hj' := B.angle_all A h hR hζ j
  rw [abs_sub_comm] at hj'
  linarith only [hc,hi',hj',hR,abs_sub_le (c i) (B.angle Z R c A.toReal i) (c j),
    abs_sub_le (B.angle Z R c A.toReal i) (B.angle Z R c A.toReal j) (c j)]

theorem edge_close (D : α → α → ℝ) {i j : α} (hi : |q i - c i| ≤ ζ)
    (hj : |q j - c j| ≤ ζ) :
    edge D c i j ≤ edge D q i j + ζ/8 := by
  rw [abs_sub_comm] at hi
  unfold edge
  linarith only [abs_sub_le (c i) (q i) (c j),abs_sub_le (q i) (q j) (c j),hi,hj]

theorem edge_mark (h : Positions x Z R c) (hR : w ≤ R) (hζ : ζ ≤ w)
    (h₀ : 0 ≤ ζ) (D : α → α → ℝ) (hn : ∀ i j, 0 ≤ D i j) {i : α}
    (hi : i ∈ Z) (hi' : B.tag Z R i = none) (j : α) :
    edge D c i j ≤ 2 * edge D (B.angle Z R c A.toReal) i j + ζ/8 := by
  cases ht : B.tag Z R j with
  | none =>
    have he := edge_close D (B.angle_single A h hi') (B.angle_single A h ht)
    unfold edge at he ⊢
    linarith only [he,hn i j,abs_nonneg (B.angle Z R c A.toReal i - B.angle Z R c A.toReal j)]
  | some z =>
    have hh := B.away_mark A h hR hζ hi (B.tag_some.mp ht)
    have hl := (abs_sub_le_iff.mp (edge_lip D (B.angle_all A h hR hζ) i j)).1
    unfold edge at hl ⊢
    linarith only [hl,hh,hR,B.width,h₀,hn i j]

theorem depth_close (G : Geometry α ι) (h : Positions x Z R c) (hR : w ≤ R)
    (hζ : ζ ≤ w) (h₀ : 0 ≤ ζ) (k : ι) (hZ : ∀ i ∉ G.outside k, i ∈ Z)
    {i : α} (hi : B.tag Z R i = none) :
    G.depth c k i ≤ 2 * G.depth (B.angle Z R c A.toReal) k i + ζ/8 := by
  by_cases ho : i ∈ G.outside k
  · rw [G.depth_zero _ _ ho,G.depth_zero _ _ ho]
    linarith only [h₀]
  obtain ⟨y,hy,he⟩ := exists_mem_eq_inf' (G.available k) (edge (G.scaled k) (B.angle Z R c A.toReal) i)
  change G.depth (B.angle Z R c A.toReal) k i = _ at he
  rw [he]
  exact (G.depth_le c k i hy).trans
    (B.edge_mark A h hR hζ h₀ _ (G.scaled_pseudo k).nonneg (hZ i ho) hi y)

variable [Fintype ι]

theorem singletons (G : Geometry α ι) (h : Positions x Z R c) (hR : w ≤ R)
    (hζ : ζ ≤ w) (h₀ : 0 ≤ ζ) {i j : α} (hi : B.tag Z R i = none)
    (hj : B.tag Z R j = none)
    (hs : ∀ k, G.scaled k i j ≤ G.base i j ∨ ∀ l ∉ G.outside k, l ∈ Z) :
    G.metric c i j ≤ 2 * G.metric (B.angle Z R c A.toReal) i j + ζ/4 := by
  let y := B.angle Z R c A.toReal
  have hn := (G.pseudo y).nonneg i j
  have h₁ : |y i - c i| ≤ ζ := B.angle_single A h hi
  have h₂ : |y j - c j| ≤ ζ := B.angle_single A h hj
  have hb : edge G.base c i j ≤ 2 * G.metric y i j + ζ/4 := by
    linarith only [edge_close G.base h₁ h₂,G.base_le y i j,hn,h₀]
  refine Finset.sup'_le _ _ fun k _ => ?_
  cases k with
  | none => exact hb
  | some k =>
    rw [Geometry.piece,shortcut]
    rcases hs k with hd | hZ
    · exact (min_le_left _ _).trans ((add_le_add hd le_rfl).trans hb)
    have hp := G.piece_le y i j (some k)
    rw [Geometry.piece,shortcut] at hp
    rcases le_total (edge (G.scaled k) y i j) (G.depth y k i + G.depth y k j) with ht | ht
    · rw [min_eq_left ht] at hp
      refine (min_le_left _ _).trans ?_
      change _ ≤ 2 * G.metric y i j + ζ/4
      linarith only [hp,edge_close (G.scaled k) h₁ h₂,hn,h₀]
    · rw [min_eq_right ht] at hp
      have hd (l : α) (hl : B.tag Z R l = none) :
          G.depth c k l ≤ 2 * G.depth y k l + ζ/8 := B.depth_close A G h hR hζ h₀ k hZ hl
      exact (min_le_right _ _).trans (show _ ≤ 2 * G.metric y i j + ζ/4 by
        linarith only [hd i hi,hd j hj,hp])

theorem far (G : Geometry α ι) (h : Positions x Z R c) (hR : w ≤ R)
    (hζ : ζ ≤ w) {i j : α} (hl : w ≤ G.metric (B.angle Z R c A.toReal) i j) :
    G.metric c i j ≤ 2 * G.metric (B.angle Z R c A.toReal) i j := by
  linarith only [hl,B.width,(abs_sub_le_iff.mp (G.metric_lip (B.angle_all A h hR hζ) i j)).1]

end Slabs
end
end SFM.CenterUpdate

