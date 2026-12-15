module
public import SFM.SparseGeometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Correcting the sparse coordinates after a change of positions

The trial functions are chosen once for a fixed exterior set at birth.
A lower envelope makes them Lipschitz in the current metric. At every
unmarked label the corrected value is independent of the intervening
history. The proof compares directly to the birth function, even if
the support was first installed at a later visit.
-/

@[expose] public section
namespace SFM.Sparse

open Finset Layers CenterUpdate
noncomputable section

variable {α : Type*} {l l₀ : α → α → ℝ} {x δ : α → ℝ} {b : ℝ}

/-- Allowed perturbation of the direct distances. A zero offset fixes a label. -/
structure Change (l₀ l : α → α → ℝ) (δ : α → ℝ) (b : ℝ) : Prop where
  old : IsPseudometric l₀
  current : IsPseudometric l
  nn : ∀ i, 0 ≤ δ i
  le : ∀ i, δ i ≤ b
  forward : ∀ i j, l i j ≤ 2 * l₀ i j + (δ i + δ j)
  backward : ∀ i j, l₀ i j ≤ 2 * l i j + (δ i + δ j)

theorem Change.static (hl : IsPseudometric l) : Change l l (fun _ => 0) 0 := by
  refine ⟨hl, hl, fun _ => le_rfl, fun _ => le_rfl, ?_, ?_⟩ <;>
    intro i j <;> linarith only [hl.nonneg i j]

/-- The position perturbation is resolved pointwise, so a pair of
unchanged labels requires no additive error. -/
theorem change_edge {d₀ d : α → α → ℝ} {q₀ q : α → ℝ}
    (h₀ : IsPseudometric d₀) (h : IsPseudometric d)
    (hn : ∀ i, 0 ≤ δ i) (hb : ∀ i, δ i ≤ b)
    (hf : ∀ i j, d i j ≤ 2 * d₀ i j + (δ i + δ j) / 2)
    (hr : ∀ i j, d₀ i j ≤ 2 * d i j + (δ i + δ j) / 2)
    (hq : ∀ i, |q i - q₀ i| ≤ 8 * δ i) :
    Change (edge d₀ q₀) (edge d q) δ b := by
  have hp (i j : α) :
      abs (|q i - q j| - |q₀ i - q₀ j|) ≤ 8 * (δ i + δ j) := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [show q i - q j - (q₀ i - q₀ j) = q i - q₀ i - (q j - q₀ j) by ring, mul_add]
    exact (abs_sub _ _).trans (add_le_add (hq i) (hq j))
  refine ⟨edge_pseudo h₀ q₀, edge_pseudo h q, hn, hb, ?_, ?_⟩
  · intro i j
    unfold edge
    linarith only [hf i j, (abs_le.mp (hp i j)).2, abs_nonneg (q₀ i - q₀ j)]
  · intro i j
    unfold edge
    linarith only [hr i j, (abs_le.mp (hp i j)).1, abs_nonneg (q i - q j)]

variable {E : Finset α} (he : E.Nonempty)

theorem Change.compare (h : Change l₀ l δ b) (i j : α) :
    contract E he l i j ≤ 2 * contract E he l₀ i j + 4 * b := by
  have hb := (h.nn i).trans (h.le i)
  have hc := contract_compare he (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ 2*b)
    (l := l) (l' := l₀) (fun u v => by linarith only [h.forward u v, h.le u, h.le v]) i j
  linarith only [hc]

variable [Fintype α]

/-- The infimum is finite even if the whole label type could be empty. -/
def envelope (l : α → α → ℝ) (x δ : α → ℝ) (i : α) :=
  univ.inf' ⟨i, mem_univ i⟩ (fun j => x j + δ j + l i j)

def persist (l : α → α → ℝ) (x δ : α → ℝ) (b : ℝ) (i : α) :=
  max 0 (envelope l x δ i - b)

theorem envelope_lip (hl : IsPseudometric l) (x δ : α → ℝ) (i j : α) :
    |envelope l x δ i - envelope l x δ j| ≤ l i j := by
  have hh (u v : α) : envelope l x δ u - envelope l x δ v ≤ l u v := by
    obtain ⟨z, hz, heq⟩ := exists_mem_eq_inf' (s := univ) ⟨v, mem_univ v⟩
      (fun j => x j + δ j + l v j)
    have ht := inf'_le (fun j => x j + δ j + l u j) hz
    unfold envelope
    linarith only [heq, ht, hl.triangle u v z]
  exact abs_sub_le_iff.mpr ⟨hh i j, (hh j i).trans_eq (hl.symm j i)⟩

theorem persist_lip (hl : IsPseudometric l) (x δ : α → ℝ) (b : ℝ) (i j : α) :
    |persist l x δ b i - persist l x δ b j| ≤ l i j := by
  unfold persist
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simpa using hl.nonneg i j
  · simpa only [sub_sub_sub_cancel_right] using envelope_lip hl x δ i j

theorem envelope_bounds (h : Change l₀ l δ b)
    (hl : ∀ i j, |x i - x j| ≤ l₀ i j / 8) (i : α) :
    x i - δ i ≤ envelope l x δ i ∧ envelope l x δ i ≤ x i + δ i := by
  constructor
  · refine le_inf' _ _ fun j _ => ?_
    linarith only [h.backward i j, h.nn i, h.nn j, h.current.nonneg i j,
      (abs_le.mp (hl i j)).2]
  · have hu := inf'_le (fun j => x j + δ j + l i j) (mem_univ i)
    rw [h.current.self i, add_zero] at hu
    exact hu

theorem persist_fixed (h : Change l₀ l δ b) (hl : ∀ i j, |x i - x j| ≤ l₀ i j / 8)
    {i : α} (hi : δ i = 0) : persist l x δ b i = max 0 (x i - b) := by
  have hp := envelope_bounds h hl i
  rw [hi, sub_zero, add_zero] at hp
  rw [persist, le_antisymm hp.2 hp.1]

theorem persist_bounds (h : Change l₀ l δ b) (hn : ∀ i, 0 ≤ x i)
    (hl : ∀ i j, |x i - x j| ≤ l₀ i j / 8) (i : α) :
    x i - 2 * b ≤ persist l x δ b i ∧ persist l x δ b i ≤ x i := by
  have hp := envelope_bounds h hl i
  exact ⟨le_trans (by linarith only [hp.1, h.le i]) (le_max_right _ _),
    max_le (hn i) (by linarith only [hp.2, h.le i])⟩

theorem persist_gap (h : Change l₀ l δ b) (hn : ∀ i, 0 ≤ x i)
    (hl : ∀ i j, |x i - x j| ≤ l₀ i j / 8) (i j : α) :
    |x i - x j| - 2 * b ≤ |persist l x δ b i - persist l x δ b j| := by
  have hi := persist_bounds h hn hl i
  have hj := persist_bounds h hn hl j
  rw [sub_le_iff_le_add, abs_le]
  constructor
  · linarith only [hi.2, hj.1, neg_le_abs (persist l x δ b i - persist l x δ b j)]
  · linarith only [hi.1, hj.2, le_abs_self (persist l x δ b i - persist l x δ b j)]


/-- Exact guarantees on a list at any current geometry. The strict
threshold for a useful pair is imposed only at its chosen height. -/
structure Current (E : Finset α) (he : E.Nonempty) (l : α → α → ℝ) (H b : ℝ)
    (v : RawSlot (Fintype.card α) → α → ℝ) : Prop where
  range : ∀ t i, 0 ≤ v t i ∧ v t i ≤ H / 8
  exterior : ∀ t i, i ∈ E → v t i = 0
  lip : ∀ t i j, |v t i - v t j| ≤ contract E he l i j
  witness : ∀ i j, 4 * H ≤ contract E he l i j →
    b ≤ H / (1024 * (levels (Fintype.card α) : ℝ)) →
    ∃ t, H / (512 * (levels (Fintype.card α) : ℝ)) ≤ |v t i - v t j|

variable [DecidableEq α]

/-- Choose at birth, before all later distance and mark updates. The
same statement covers direct current construction by taking zero error. -/
theorem persistent (hl : IsPseudometric l₀) {H : ℝ} (hH : 0 < H) :
    ∃ x : RawSlot (Fintype.card α) → α → ℝ,
      ∀ (l : α → α → ℝ) (δ : α → ℝ) (b : ℝ), Change l₀ l δ b →
        (∀ t i, δ i = 0 → persist l (x t) δ b i = max 0 (x t i - b)) ∧
        Current E he l H b (fun t => persist l (x t) δ b) := by
  obtain ⟨x, hx, hext, hlip, hgap⟩ := raw he hl hH
  have hraw (t : RawSlot (Fintype.card α)) (i j : α) :
      |x t i - x t j| ≤ l₀ i j / 8 :=
    (hlip t i j).trans (div_le_div_of_nonneg_right (contract_le he l₀ i j) (by norm_num))
  refine ⟨x, ?_⟩
  intro l δ b h
  have hb (t : RawSlot (Fintype.card α)) :=
    persist_bounds h (fun i => (hx t i).1) (hraw t)
  have hext' (t : RawSlot (Fintype.card α)) (i : α) (hi : i ∈ E) :
      persist l (x t) δ b i = 0 :=
    le_antisymm ((hb t i).2.trans_eq (hext t i hi)) (le_max_left _ _)
  refine ⟨fun t _ hi => persist_fixed h (hraw t) hi,
    fun t i => ⟨le_max_left _ _, (hb t i).2.trans (hx t i).2⟩, hext',
    fun t => descend he _ (hext' t) (persist_lip h.current (x t) δ b), ?_⟩
  intro i j hij hb'
  have hp : (0 : ℝ) < levels (Fintype.card α) := by exact_mod_cast levels_pos _
  have hh : (1 : ℝ) ≤ levels (Fintype.card α) := by
    exact_mod_cast (show 1 ≤ levels (Fintype.card α) from levels_pos _)
  have hm : b ≤ H / 2 := hb'.trans ((div_le_iff₀ (by positivity)).mpr (by
    nlinarith only [hH, mul_le_mul_of_nonneg_left hh hH.le]))
  obtain ⟨t, ht⟩ := hgap i j (by linarith only [h.compare he i j, hij, hm, hH])
  have hd : H / (256 * (levels (Fintype.card α) : ℝ)) =
      4 * (H / (1024 * (levels (Fintype.card α) : ℝ))) := by field_simp; norm_num
  have hd' : H / (512 * (levels (Fintype.card α) : ℝ)) =
      2 * (H / (1024 * (levels (Fintype.card α) : ℝ))) := by field_simp; norm_num
  exact ⟨t, le_trans (by linarith only [hd, hd', ht, hb'])
    (persist_gap h (fun k => (hx t k).1) (hraw t) i j)⟩

theorem direct (hl : IsPseudometric l) {H : ℝ} (hH : 0 < H) :
    ∃ v, Current E he l H 0 v := by
  obtain ⟨x, hx⟩ := persistent he hl hH
  exact ⟨_, (hx l (fun _ => 0) 0 (Change.static hl)).2⟩

end
end SFM.Sparse
