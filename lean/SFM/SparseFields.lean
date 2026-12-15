module
public import SFM.SparseGrid
public import SFM.BaseFieldFold
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Separation by the actual measured sparse fields

We apply the public plateau map to the scaled raw coordinate. All
measured values are integer mesh ticks. The two errors at the two
endpoints of a witness pair consume at most half of its guaranteed gap.
-/

@[expose] public section
namespace SFM.Sparse
open Budget BaseField Layers Finset
noncomputable section

variable {α : Type*} {E : Finset α} {he : E.Nonempty}
  {l : α → α → ℝ} {n d : ℕ} {s : Scale} {r a ε ζ b : ℝ} {j : HeightIndex n}

/-- A scaled input to the common map for a selected height. -/
structure Input (E : Finset α) (he : E.Nonempty) (l : α → α → ℝ)
    (a ζ : ℝ) (k : ℕ) (x : α → ℝ) : Prop where
  range : ∀ i, 0 ≤ x i ∧ x i ≤ span ζ k
  exterior : ∀ i, i ∈ E → x i = 0
  lip : ∀ i j, |x i - x j| ≤ a * contract E he l i j

def measured (ε ζ : ℝ) (k : ℕ) (x : α → ℝ) (i : α) :=
  roundRamp ε ζ k (x i)

namespace Input

variable {k : ℕ} {x : α → ℝ} (h : Input E he l a ζ k x)
include h

theorem range' (heps : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ) (i : α) :
    0 ≤ measured ε ζ k x i ∧ measured ε ζ k x i ≤ span ζ k :=
  ramp_range heps hε hζ (h.range i).1 (h.range i).2

theorem lattice (heps : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ) (i : α) :
    ∃ m : ℕ, m ≤ 2 ^ k ∧ measured ε ζ k x i = (m : ℝ) * ζ :=
  ramp_lattice heps hε hζ (h.range i).1 (h.range i).2

theorem zero (hε : ε < 1) (hζ : 0 < ζ) {i : α} (hi : i ∈ E) :
    measured ε ζ k x i = 0 := by
  rw [measured, h.exterior i hi, (ramp_endpoints hε hζ k).1]

theorem lip' (heps : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ)
    (hn : (k : ℝ) * ε ≤ 1/2) (i u : α) :
    |measured ε ζ k x i - measured ε ζ k x u| ≤ 2*a*contract E he l i u + ζ := by
  refine le_trans (ramp_lip heps hε hζ hn (h.range i).1 (h.range i).2
    (h.range u).1 (h.range u).2) ?_
  rw [mul_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (h.lip i u) zero_le_two) _

theorem retain {L : ℝ} (hL : 0 < L) (heps : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ)
    (hnarrow : ε ≤ 1 / (8192 * L)) (hfine : ζ ≤ span ζ k / (8192 * L))
    (i u : α) (hgap : span ζ k / (512 * L) ≤ |x i - x u|) :
    span ζ k / (1024 * L) ≤ |measured ε ζ k x i - measured ε ζ k x u| := by
  have h1 := mul_le_mul_of_nonneg_right hnarrow (span_pos hζ k).le
  rw [div_mul_eq_mul_div, one_mul] at h1
  have herr (y : α) : |measured ε ζ k x y - x y| ≤ ε * span ζ k + ζ / 2 :=
    ramp_error heps hε hζ (h.range y).1 (h.range y).2
  have hi := herr i
  rw [abs_sub_comm] at hi
  have hd : span ζ k / (512 * L) = 16 * (span ζ k / (8192 * L)) := by
    field_simp
    ring
  have hd' : span ζ k / (1024 * L) = 8 * (span ζ k / (8192 * L)) := by
    field_simp
    ring
  linarith only [h1, hd, hd', hi, herr u, hfine, hζ, hgap,
    abs_sub_le (x i) (measured ε ζ k x i) (x u),
    abs_sub_le (measured ε ζ k x i) (measured ε ζ k x u) (x u)]

end Input

variable [Fintype α]

abbrev FieldIndex (n m : ℕ) := HeightIndex n × RawSlot m

theorem fieldIndex_card (n m : ℕ) :
    Fintype.card (FieldIndex n m) =
      (Nat.clog 2 (n^2)+1) * (256 * levels m ^ 2) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod, slot_card, Fintype.card_bool]
  ring

namespace Grid

variable (g : Grid s n (Fintype.card α) r a ε ζ d)
  {v : RawSlot (Fintype.card α) → α → ℝ}
  (h : Current E he l (height a (BaseField.span ζ d) j) b v)
include g h

theorem input (t : RawSlot (Fintype.card α)) :
    Input E he l a ζ (d+j) (fun i => a * v t i) := by
  have ha := g.span.slope_pos
  refine ⟨fun i => ⟨mul_nonneg ha.le (h.range t i).1, ?_⟩, ?_, ?_⟩
  · rw [← g.identity j]
    exact mul_le_mul_of_nonneg_left (by linarith only [h.range t i]) ha.le
  · intro i hi
    rw [h.exterior _ i hi, mul_zero]
  · intro i u
    rw [← mul_sub, abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (h.lip t i u) ha.le

theorem retain (i u : α)
    (hfloor : 2 * baseFloor s r ≤ contract E he l i u)
    (hu : contract E he l i u ≤ 8 * height a (BaseField.span ζ d) j)
    (hd : 4 * height a (BaseField.span ζ d) j ≤ contract E he l i u)
    (hb : b = 0 ∨ (r ≤ s.p (-960000) ∧ b ≤ s.p (-31359999))) :
    ∃ t : RawSlot (Fintype.card α),
      contract E he l i u ≤ (8192 * (levels (Fintype.card α) : ℝ) / a) *
        |measured ε ζ (d+j) (fun w => a * v t w) i -
          measured ε ζ (d+j) (fun w => a * v t w) u| := by
  have hL : (0 : ℝ) < levels (Fintype.card α) := by exact_mod_cast levels_pos _
  have hsurv := g.span.survives _ hL g.levels_le hfloor j hu hb
  obtain ⟨t, ht⟩ := h.witness i u hd hsurv
  have ha := g.span.slope_pos
  have hgap := (g.input h t).retain hL g.positive.le g.lt_one g.tick.pos g.narrow
    (g.fine j) i u (by
      rw [← g.identity j, mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left ht ha.le)
  refine ⟨t, hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hgap (by positivity)))⟩
  rw [← g.identity j]
  field_simp
  exact le_of_eq (by ring)

end Grid

end
end SFM.Sparse
