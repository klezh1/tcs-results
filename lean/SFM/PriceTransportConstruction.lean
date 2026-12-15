module

public import SFM.PriceTransportBoard
public import SFM.SparseSeparation

/-!
# Constructing simultaneous transport pilots from the metric

The start and end heights can be any public bounds on the aspect
ratio. No widths enter the construction. A single clipped family at
each level and 32 times the logarithmic distortion in bins suffice.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset Sparse
open scoped Classical
noncomputable section

variable {T : Type*} [Fintype T] {D : T → T → ℝ}

abbrev bins (n : ℕ) := 32 * Sparse.levels n

abbrev Fields (T : Type*) [Fintype T] (D : T → T → ℝ) (L : ℕ) :=
  Board D (Slot (Fintype.card T)) L (bins (Fintype.card T))

/-- The measured price has this many cut terms in one trial. -/
def passes (n L : ℕ) := 4096 * L * Sparse.levels n ^ 3

theorem steps_count (n L : ℕ) :
    Board.total (Slot n) L (bins n) = passes n L := by
  simp only [Board.total, Slot, bins, Fintype.card_prod, Fintype.card_fin, passes]
  ring

theorem field_count (n L : ℕ) :
    Fintype.card (Fin L × Slot n) * bins n = passes n L := by
  simp only [Slot, bins, Fintype.card_prod, Fintype.card_fin, passes]
  ring

variable [DecidableEq T]

private theorem one_level (hd : Anchor.Geometry univ D) {H : ℝ} (hh : 0 < H) :
    ∃ y : Sparse.Slot (Fintype.card T) → T → ℝ,
      (∀ z i, 0 ≤ y z i ∧ y z i ≤ bins (Fintype.card T)) ∧
      (∀ z i j, H * |y z i - y z j| ≤ (bins (Fintype.card T) : ℝ) * D i j) ∧
      ∀ i j, H / 2 ≤ D i j → ∃ z, 2 ≤ |y z i - y z j| := by
  obtain ⟨v,hv,hl,hs⟩ := Sparse.clipped hd hh
  let B := (bins (Fintype.card T) : ℝ)
  have hb : 0 ≤ B := Nat.cast_nonneg _
  let y := fun z i => B * v z i / H
  have he (z) (i j : T) : H * |y z i - y z j| = B * |v z i - v z j| := by
    rw [show y z i - y z j = B * (v z i - v z j) / H by
      simp only [y, ← sub_div, mul_sub]]
    rw [abs_div, abs_mul, abs_of_nonneg hb, abs_of_pos hh, mul_div_cancel₀ _ hh.ne']
  refine ⟨y, ?_, ?_, ?_⟩
  · intro z i
    exact ⟨div_nonneg (mul_nonneg hb (hv z i).1) hh.le,
      (div_le_iff₀ hh).mpr (mul_le_mul_of_nonneg_left (hv z i).2 hb)⟩
  · intro z i j
    rw [he]
    exact mul_le_mul_of_nonneg_left (hl z i j) hb
  · intro i j h
    obtain ⟨z,hz⟩ := hs i j h
    refine ⟨z,(mul_le_mul_iff_right₀ hh).mp ?_⟩
    rw [he]
    have hp : (0 : ℝ) < Sparse.levels (Fintype.card T) := by
      exact_mod_cast Sparse.levels_pos _
    have hw := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hp)).mp hz
    simp only [B, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hw]

theorem construct_exact (hd : Anchor.Geometry univ D) {L : ℕ} (hl : 0 < L)
    {H : ℝ} (hh : 0 < H)
    (ht : ∀ i j, D i j ≤ H) (hb : ∀ i j, i ≠ j → H / 2^L ≤ D i j) :
    ∃ g : Fields T D L, ∀ n, g.height n = H / 2^n := by
  let r (n : ℕ) := H / 2 ^ n
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have he (n : ℕ) : r (n+1) = r n / 2 := by
    simp only [r, pow_succ]
    ring
  choose v hv hlip hs using fun l : Fin L => one_level hd (hr l)
  refine ⟨⟨hl, r, hr, he, ?_, hb, (fun a => v a.1 a.2), ?_, ?_, ?_⟩, fun _ => rfl⟩
  · simpa only [r, pow_zero, div_one] using ht
  · exact fun a => hv _ _
  · exact fun a => hlip _ _
  · intro l i j
    rw [he]
    exact hs _ i j

theorem construct (hd : Anchor.Geometry univ D) {L : ℕ} (hl : 0 < L)
    {H : ℝ} (hh : 0 < H)
    (ht : ∀ i j, D i j ≤ H) (hb : ∀ i j, i ≠ j → H / 2^L ≤ D i j) :
    Nonempty (Fields T D L) :=
  (construct_exact hd hl hh ht hb).nonempty

namespace Board

variable {α ι : Type*} [DecidableEq α] {L : ℕ}
    (g : Fields T D L) (tile : ι → T) (A : ι → Finset α) (P : Finset α) (u : List ι)

omit [DecidableEq T] in
theorem length (t : ℝ) : (g.pilot tile t).len = passes (Fintype.card T) L :=
  steps_count _ _

theorem calibration (hd : Anchor.Geometry univ D) (f : Finset α → ℝ) :
    g.lottery.mean (fun t => (g.pilot tile t).cap A P u f) ≤
      2 * passes (Fintype.card T) L * diameter D (quotient A P u tile f) := by
  have h := g.mean_cap tile A P u f (Sparse.nn hd)
  rw [mul_assoc 2 _ (bins _ : ℝ), ← Nat.cast_mul, field_count] at h
  exact h

end Board
end
end SFM.PriceTransport
