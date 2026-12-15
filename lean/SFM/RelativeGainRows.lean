module
public import SFM.RelativeGainRowSlots

/-!
# Posterior movement for the controller at a finite prefix

The decoder takes the current normalized law and the weights that were
used to form all previous graphs. No consistency with a chosen future
experiment is required. The only constraints on the past are the current
normalization and that the current retained event is recovery from the
known birth time with no removals since birth.
-/

@[expose] public section
namespace SFM.RelativeGain.Rows
open Finset Resample Movement InformationCost InternalPrice.Rates
open scoped Classical
noncomputable section

variable {L I α : Type*} [Fintype I]
    (s : Budget.Scale) (n R t : ℕ) (μ : Law I)
    (X : L → I → Bool) (W : ℕ → I → ℝ) (E : ℕ → I → Prop)
    (G : I → Prop) (label : α → L)

/-- Conditions at the launch of a prospective experiment. Only positive
posterior rows must have the indicated meaning for the retention flag. -/
structure Check : Prop where
  size : s.n = n
  time : t ≤ R
  rows : ∀ x, μ.p x = W t x / ∑ y, W t y
  born : ∃ a, ∀ x, 0 < μ.p x → (G x ↔ ∀ j, a ≤ j → j ≤ t → ¬ E j x)
  limit : 1 - prob μ.p G ≤ ε s
  distinct : ∀ i j, i ≠ j →
    1 / (s.n * s.p 64) ≤ distance μ G (fun i => X (label i)) i j

namespace Check
variable {s n R t μ X W E G label} (A : Check s n R t μ X W E G label)
include A

theorem half : 1 / 2 ≤ prob μ.p G :=
  by linarith only [A.limit, Margin.ε_small s]

theorem scales (x : ℝ) (hx : 1 / s.n^3 ≤ x) (hx' : x ≤ 2) :
    ∃ l : Levels n, x ≤ unit l ∧ unit l ≤ 2 * x := by
  have hn : 2 ≤ n := by
    have hh := (Margin.ordinary_factor s).trans (s.mono (show (1 : ℤ) ≤ 32000000 by decide))
    rw [s.unit, A.size] at hh
    exact_mod_cast hh
  rw [A.size] at hx
  exact round_up hn hx hx'

theorem eligible (d : ℝ) (i j : L) (h : prob μ.p (fun x => X i x ≠ X j x) ≤ d) :
    rowEligible X (W t) d i j := by
  simpa only [rowEligible, prob, A.rows, div_mul_eq_mul_div, ← sum_div] using h

variable [Fintype L]

theorem read_flag (l : Levels n) (hl : ε s ≤ unit l) :
    Reads μ ((rowRecords X W E s n R t).record l) G := by
  obtain ⟨a, h⟩ := A.born
  intro x y hx hy he
  rw [h x hx, h y hy]
  exact forall_congr' fun j => forall_congr' fun _ => forall_congr' fun hj =>
    not_congr (erased X W E s A.time hl hj he)

omit A in
private theorem side (x y u v o : Bool)
    (h : bitValue x - bitValue y = bitValue u - bitValue v) :
    (x = o ∧ y = !o) ↔ (u = o ∧ v = !o) := by
  cases x <;> cases y <;> cases u <;> cases v <;> cases o <;>
    norm_num [bitValue] at h <;> simp

theorem read_sign (i j : L) (l : Levels n)
    (hl : prob μ.p (fun x => X i x ≠ X j x) ≤ unit l) (F : I → Prop)
    (hf : Reads μ ((rowRecords X W E s n R t).record l) F) (o : Bool) :
    Reads μ ((rowRecords X W E s n R t).record l) (oriented F (X i) (X j) o) := by
  intro x y hx hy he
  have h := (graph_covers X W (unit l) t).determines (mem_univ i) (mem_univ j)
    (A.eligible _ i j hl) (fun k => bitValue (X k x)) (fun k => bitValue (X k y))
    (fun _ _ hh => difference X W E s A.time he hh)
  exact and_congr (hf x y hx hy he) (side _ _ _ _ _ h)

omit [Fintype L] in
theorem lower (i j : α)
    (h : 0 < prob μ.p (fun x => X (label i) x ≠ X (label j) x)) :
    s.p (-32000065) ≤ gap G (X (label i)) (X (label j)) μ.p := by
  have hne : i ≠ j := by
    intro he
    simp [he, prob, flag] at h
  exact Margin.floor s A.half (A.distinct i j hne)

theorem ordinary (i j : α) :
    LocalCover μ (rowRecords X W E s n R t)
      (fun _ => True) (X (label i)) (X (label j)) (s.p 1) := by
  intro hp
  simp only [gap_eq, true_and] at hp ⊢
  have hf := A.lower i j hp
  rw [gap_eq] at hf
  have hh := hf.trans (prob_mono μ.nonneg (fun _ h => h.2))
  obtain ⟨l, hl, hd⟩ := A.scales _ ((Margin.floor_order s).trans hh)
    ((prob_le_one μ.nonneg μ.total _).trans (by norm_num))
  refine ⟨l, ?_, A.read_sign _ _ l hl _ (by simp [Reads])⟩
  exact hd.trans ((mul_le_mul_of_nonneg_right (Margin.ordinary_factor s) hp.le).trans_eq
    (mul_comm _ _))

theorem conditional (i j : α) :
    LocalCover μ (rowRecords X W E s n R t) G (X (label i)) (X (label j)) (κ s) := by
  intro hp
  let g := gap G (X (label i)) (X (label j)) μ.p
  let m := prob μ.p (fun x => X (label i) x ≠ X (label j) x)
  have hm : m ≤ 1 := prob_le_one μ.nonneg μ.total _
  obtain ⟨l, hx, hx'⟩ := A.scales (max m (ε s)) ((Margin.ε_lower s).trans
    (le_max_right _ _)) (max_le (hm.trans (by norm_num)) ((Margin.ε_small s).trans (by norm_num)))
  obtain ⟨hl, hl'⟩ := max_le_iff.mp hx
  refine ⟨l, ?_, A.read_sign _ _ l hl G (A.read_flag l hl')⟩
  have h₁ : m ≤ g + ε s := by
    have he := (gap_le_joint μ G (X (label i)) (X (label j))).trans (add_le_add_right A.limit _)
    simpa only [gap_eq (fun _ => True), true_and, m, g] using he
  have h₂ : max m (ε s) ≤ g + ε s := max_le h₁ (le_add_of_nonneg_left hp.le)
  have hf : s.p (-32000065) ≤ g := by
    rw [gap_eq] at hp
    exact A.lower i j (hp.trans_le (prob_mono μ.nonneg (fun _ h => h.2)))
  have h₃ := mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr (two_le s))
  change unit l ≤ g * κ s
  linarith only [h₂, hx', h₃, floor_cost s]

variable {V : Type*} [Fintype V] {ν : Law V} {π : V → I}

theorem both (p : Projects μ ν π) (i j : α) :
    let R' := RelativeGain.complete ν (pull π (rowRecords X W E s n R t))
    Covered ν R' (fun _ => True) (bits π X (label i)) (bits π X (label j)) (s.p 1) ∧
      Covered ν R' (fun x => G (π x)) (bits π X (label i)) (bits π X (label j)) (κ s) :=
  ⟨p.covered (A.ordinary i j), p.covered (A.conditional i j)⟩

end Check
end
end SFM.RelativeGain.Rows
