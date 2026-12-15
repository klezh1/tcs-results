module
public import SFM.SparseSafe

/-!
# A separating list for coarse windows with no common masks

In a coarse window the base transport distance is at most the
position difference divided by sixteen, plus one thirty-second of
a mesh step. A binary code supplies separating coordinates. Its bits
only move scores inside their existing slots. Accordingly every mask
is a plain position prefix or a constant, and the entire list has
zero mask residual at the original maximizing base.
-/

@[expose] public section
namespace SFM.Sparse.Safe
open Finset BaseField BaseField.Slots Widths Folds
noncomputable section

variable {α : Type} [Fintype α] {N K : ℕ} {u δ b : ℝ} {q : α → ℝ}

abbrev Digit (α : Type) [Fintype α] := Fin (Nat.clog 2 (Fintype.card α))

abbrev Index (α : Type) [Fintype α] := Option (Digit α)

def code (α : Type) [Fintype α] : α ↪ (Digit α → Bool) :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _)).some

def column (i : α) : Index α → Bool
  | none => false
  | some k => code α i k

def bump (N : ℕ) (b u δ : ℝ) (q : α → ℝ) (k : Index α) (i : α) :=
  if column i k then move N b u (2 * q i - δ/2) else 0

def fields (N : ℕ) (b u δ : ℝ) (q : α → ℝ) (k : Index α) (i : α) :=
  q i - δ / 2 + bump N b u δ q k i

theorem bump_limit (hu : 0 < u) (N : ℕ) (b δ : ℝ)
    (q : α → ℝ) (k : Index α) (i : α) : |bump N b u δ q k i| ≤ u/8 := by
  unfold bump
  split
  · exact (size hu _ _ _).le
  · rw [abs_zero]; positivity

theorem first_diff (N : ℕ) (b u δ : ℝ) (q : α → ℝ) (i j : α) :
    fields N b u δ q none i - fields N b u δ q none j = q i - q j := by
  simp only [fields,bump,column,Bool.false_eq_true,ite_false,add_zero,sub_sub_sub_cancel_right]

theorem bit_gap (hu : 0 < u) (N : ℕ) (b δ : ℝ) (q : α → ℝ) {i j : α} (h : i ≠ j) :
    ∃ k : Index α, |bump N b u δ q k i - bump N b u δ q k j| = u/8 := by
  have hh : ∃ k, code α i k ≠ code α j k := by
    by_contra! he
    exact h ((code α).injective (funext he))
  obtain ⟨k,hk⟩ := hh
  refine ⟨some k,?_⟩
  cases hi : code α i k <;> cases hj : code α j k <;>
    simp only [bump,column,hi,hj,ne_eq,not_true_eq_false,Bool.false_eq_true,ite_false,
      ite_true,sub_zero,zero_sub,abs_neg,size hu] at hk ⊢

theorem separates (hu : 0 < u) (N : ℕ) (b δ : ℝ) {D : α → α → ℝ}
    (hd : ∀ i, D i i = 0) (hc : ∀ i j, D i j ≤ u/32 + |q i - q j|/16) (i j : α) :
    ∃ k, D i j ≤ |fields N b u δ q k i - fields N b u δ q k j| := by
  by_cases he : i = j
  · subst j
    exact ⟨none,by rw [hd,sub_self,abs_zero]⟩
  by_cases h : D i j ≤ |q i - q j|
  · exact ⟨none,by rw [first_diff]; exact h⟩
  obtain ⟨k,hk⟩ := bit_gap hu N b δ q he
  have ht := abs_sub_le (fields N b u δ q k i - fields N b u δ q k j) 0 (q i - q j)
  rw [sub_zero,zero_sub,abs_neg,show fields N b u δ q k i - fields N b u δ q k j -
      (q i-q j) = bump N b u δ q k i - bump N b u δ q k j by unfold fields; ring,hk] at ht
  exact ⟨k,by linarith only [hc i j,h,ht,hu]⟩

theorem plus_mask (hu : 0 < u) (b δ : ℝ) (q : α → ℝ) (k : Index α) (t : Fin N) :
    masks N b u q (fields N b u δ q) ((k,true),t) =
      upperSet q ((level b u t + δ/2)/2) := by
  ext i
  simp only [masks,score,ite_true,mem_upperSet,Pi.add_apply,fields]
  change level b u t ≤ _ ↔ _
  rw [show q i + (q i - δ/2 + bump N b u δ q k i) =
      2*q i - δ/2 + bump N b u δ q k i by ring]
  have h : level b u t ≤ 2*q i-δ/2 + bump N b u δ q k i ↔ level b u t ≤ 2*q i-δ/2 := by
    unfold bump
    split
    · exact same hu b _ t
    · rw [add_zero]
  rw [h]
  constructor <;> intro H <;> linarith only [H]

theorem minus_mask (hu : 0 < u) (K : ℕ) (δ : ℝ) (q : α → ℝ)
    (k : Index α) (t : Fin N) :
    let b := midpoint (-(K:ℝ)*u) δ u
    masks N b u q (fields N b u δ q) ((k,false),t) =
      if t.val < K then univ else ∅ := by
  let b := midpoint (-(K:ℝ)*u) δ u
  ext i
  change i ∈ masks N b u q (fields N b u δ q) ((k,false),t) ↔ _
  simp only [masks,score,Bool.false_eq_true,ite_false,mem_upperSet,Pi.sub_apply,fields]
  change level b u t ≤ _ ↔ _
  rw [show q i - (q i - δ/2 + bump N b u δ q k i) =
      δ/2 - bump N b u δ q k i by ring]
  rw [show level b u t ≤ δ/2 - bump N b u δ q k i ↔ t.val < K from
    companion hu K δ (bump_limit hu _ _ _ _ _ _) t]
  split <;> simp_all only [mem_univ,notMem_empty]

theorem masks_zero {β : Type} [Fintype β] [DecidableEq β] (e : β → α)
    (hu : 0 < u) (K N : ℕ) (δ : ℝ) (q : α → ℝ)
    {f : Finset β → ℝ} {g : β → ℝ} (hf : IsSubmodular f) (he : f ∅ = 0)
    (hg : IsBase f g) (hq : lovasz f (q ∘ e) = ∑ i, (q ∘ e) i * g i) :
    let b := midpoint (-(K:ℝ)*u) δ u
    CountSort.energy (masks N b u (q ∘ e) (fun k => fields N b u δ q k ∘ e)) f g = 0 := by
  let b := midpoint (-(K:ℝ)*u) δ u
  let M := masks N b u (q ∘ e) (fun k => fields N b u δ q k ∘ e)
  have hp (w) (x : β) : x ∈ M w ↔ e x ∈ masks N b u q (fields N b u δ q) w := by
    simp only [M,masks,mem_upperSet,score]
    split <;> rfl
  change CountSort.energy M f g = 0
  apply sum_eq_zero
  rintro ⟨⟨k,s⟩,t⟩ _
  cases s
  · have h : M ((k,false),t) = if t.val < K then univ else ∅ := by
      ext x
      rw [hp]
      have hh := minus_mask hu K δ q k t
      change masks N b u q (fields N b u δ q) _ = _ at hh
      rw [hh]
      split <;> simp
    rw [h]
    split
    · exact residual_univ hg
    · simp [Widths.residual,he]
  · have h : M ((k,true),t) = upperSet (q ∘ e) ((level b u t + δ/2)/2) := by
      ext x
      rw [hp,plus_mask hu,mem_upperSet,mem_upperSet]
      rfl
    rw [h]
    exact upper_tight hf he hg hq _

end
end SFM.Sparse.Safe
