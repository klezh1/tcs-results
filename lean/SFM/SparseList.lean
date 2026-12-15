module
public import SFM.SparseWidths
import Mathlib.Tactic.Positivity

/-!
# One finite public list per support

The list has the same index type at every visit. Inactive slots are
constant zero. Its underlying birth functions are chosen before the
future direct metric and mark offsets, and its measured values persist
off the marks. All gap bounds concern actual rounded fields.
-/

@[expose] public section
namespace SFM.Sparse
open Finset Budget BaseField EpochCounts Layers
open scoped Classical
noncomputable section

variable {χ ι : Type*} [Fintype χ] {E : Finset χ} {he : E.Nonempty}
  {l l₀ : χ → χ → ℝ} {n d : ℕ} {s : Scale}
  {r a ε ζ b : ℝ} {lift : ι ↪ χ} {q w : ι → ℝ} {raw : ι → ι → ℝ}

abbrev Data (χ : Type*) [Fintype χ] (n : ℕ) :=
  HeightIndex n → RawSlot (Fintype.card χ) → χ → ℝ

def distortion (m : ℕ) (a : ℝ) := 8192 * (levels m : ℝ) / a

structure Series (s : Scale) (E : Finset χ) (he : E.Nonempty)
    (l : χ → χ → ℝ) (r a ε ζ b : ℝ) (d : ℕ) (v : Data χ n) : Prop where
  grid : Grid s n (Fintype.card χ) r a ε ζ d
  current : ∀ j : HeightIndex n, Current E he l (height a (span ζ d) j) b (v j)
  perturb : b = 0 ∨ (r ≤ s.p (-960000) ∧ b ≤ s.p (-31359999))

/-- The scaled coordinate before the plateau map. -/
def prefield (a : ℝ) (v : Data χ n) (t : FieldIndex n (Fintype.card χ)) :=
  fun i => a * v t.1 t.2 i

def entry (r a ε ζ : ℝ) (d : ℕ) (v : Data χ n) (t : FieldIndex n (Fintype.card χ)) :=
  if active a (span ζ d) r t.1 then measured ε ζ (d+t.1) (prefield a v t) else 0

namespace Series

theorem prepare [DecidableEq χ] (he : E.Nonempty)
    (g : Grid s n (Fintype.card χ) r a ε ζ d) (hl : IsPseudometric l₀) :
    ∃ x : Data χ n, ∀ (l : χ → χ → ℝ) (δ : χ → ℝ) (b : ℝ),
      Change l₀ l δ b → (b = 0 ∨ (r ≤ s.p (-960000) ∧ b ≤ s.p (-31359999))) →
      ∃ v : Data χ n, Series s E he l r a ε ζ b d v ∧
        ∀ t i, δ i = 0 → entry r a ε ζ d v t i =
          entry r a ε ζ d (fun j y z => max 0 (x j y z - b)) t i := by
  choose x hx using fun j : HeightIndex n => persistent he hl (g.span.height_pos j)
  refine ⟨x, ?_⟩
  intro l δ b h hb
  let v : Data χ n := fun j y => persist l (x j y) δ b
  refine ⟨v, ⟨g, fun j => (hx j l δ b h).2, hb⟩, ?_⟩
  intro t i hi
  unfold entry
  split
  · unfold measured prefield v
    rw [(hx t.1 l δ b h).1 _ _ hi]
  · rfl

theorem direct [DecidableEq χ] (he : E.Nonempty)
    (g : Grid s n (Fintype.card χ) r a ε ζ d) (hl : IsPseudometric l) :
    ∃ v : Data χ n, Series s E he l r a ε ζ 0 d v := by
  obtain ⟨_, hx⟩ := prepare he g hl
  obtain ⟨v, hv, _⟩ := hx _ _ _ (Change.static hl) (Or.inl rfl)
  exact ⟨v, hv⟩

variable {v : Data χ n} (h : Series s E he l r a ε ζ b d v)
include h

theorem fold (t : FieldIndex n (Fintype.card χ)) :
    Fold E he l a ε ζ (d+t.1) (prefield a v t) :=
  h.grid.fold t.1 (h.grid.input (h.current t.1) t.2)

theorem exterior (t : FieldIndex n (Fintype.card χ)) {i : χ} (hi : i ∈ E) :
    entry r a ε ζ d v t i = 0 := by
  unfold entry
  split
  · exact (h.fold t).toInput.zero h.grid.lt_one h.grid.tick.pos hi
  · rfl

theorem lattice (t : FieldIndex n (Fintype.card χ)) (i : χ) :
    ∃ m : ℕ, m ≤ 2^(d+t.1.val) ∧ entry r a ε ζ d v t i = (m : ℝ) * ζ := by
  unfold entry
  split
  · exact (h.fold t).toInput.lattice h.grid.positive.le h.grid.lt_one h.grid.tick.pos i
  · exact ⟨0, Nat.zero_le _, by simp⟩

theorem lip (hl : IsPseudometric l) (t : FieldIndex n (Fintype.card χ)) (i j : χ) :
    |entry r a ε ζ d v t i - entry r a ε ζ d v t j| ≤ 2*a*contract E he l i j + ζ := by
  unfold entry
  split
  · exact (h.fold t).toInput.lip' h.grid.positive.le h.grid.lt_one h.grid.tick.pos
      (h.grid.small t.1) i j
  · rw [Pi.zero_apply, Pi.zero_apply, sub_self, abs_zero]
    exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two h.grid.span.slope_pos.le)
      ((contract_pseudo he hl).nonneg i j)) h.grid.tick.pos.le

/-- A need for a sparse field is tested only on distinct representatives. -/
theorem witness (b0 : Live s lift q w raw l r) (hr : 0 ≤ r)
    (i j : ι) (hij : i ≠ j)
    (hne : 2 * basal s w q raw i j ≤ contract E he l (lift i) (lift j)) :
    ∃ t : FieldIndex n (Fintype.card χ), active a (span ζ d) r t.1 ∧
      contract E he l (lift i) (lift j) ≤ distortion (Fintype.card χ) a *
        |entry r a ε ζ d v t (lift i) - entry r a ε ζ d v t (lift j)| := by
  obtain ⟨hf,_,hm⟩ := needed s (b0.coeff i) (b0.coeff j) (b0.distinct i j hij)
    (b0.raw_le i j) hr ((contract_le he l _ _).trans (b0.direct i j)) hne
  obtain ⟨k, hk, _, h1, h2⟩ := h.grid.span.choose h.grid.size hf hm
  obtain ⟨t, ht⟩ := h.grid.retain (h.current k) _ _ hf h1 h2 h.perturb
  refine ⟨(k,t),hk,?_⟩
  rw [entry, ite_eq_left hk]
  exact ht

theorem cover (b0 : Live s lift q w raw l r) (hl : IsPseudometric l) (hr : 0 ≤ r)
    {u : ℝ} (i j : ι)
    (hd : 2 * basal s w q raw i j ≤ u)
    (hv : ∀ t, distortion (Fintype.card χ) a *
      |entry r a ε ζ d v t (lift i) - entry r a ε ζ d v t (lift j)| ≤ u) :
    max (basal s w q raw i j) (contract E he l (lift i) (lift j)) ≤ u := by
  have hh := b0.nonneg i j
  refine max_le (by linarith only [hd,hh]) ?_
  by_cases hij : i = j
  · subst j
    rw [(contract_pseudo he hl).self]
    linarith only [hd,hh]
  rcases le_total (contract E he l (lift i) (lift j)) (2 * basal s w q raw i j) with h' | h'
  · exact h'.trans hd
  obtain ⟨t,_,ht⟩ := h.witness b0 hr i j hij h'
  exact ht.trans (hv t)

end Series

end
end SFM.Sparse
