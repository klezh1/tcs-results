module

public import SFM.Layers

/-!
# From one exchange layer to a complete ordering estimate

The entering and leaving greedy vectors live on the same interval minors.
The two one-layer bounds charge the same sum of local transport costs.
A finite maximum over the sequence of losses then controls every layer
and its total transport, provided the inversion slope is small enough.
-/

@[expose] public section

namespace SFM.Competitor

open Finset SignBase Widths Intervals Layers Transport

/-- A single charge witnesses both loss growth and the transport bound. -/
def Step (β η N J x y : ℝ) : Prop :=
  ∃ w : ℝ, 0 ≤ w ∧ y ≤ x + η * w ∧ β * w ≤ 2 * (J + 2 * N * x) + x + y

section Exchange

variable {α δ δ' κ ι : Type*} [Fintype α] [DecidableEq α]
  [LinearOrder δ] [LinearOrder δ'] [LinearOrder κ]
  {τ : κ → Type*} [∀ k, Fintype (τ k)] [∀ k, DecidableEq (τ k)]
  {P : κ → Finset α} {e : ∀ k, τ k ↪ α}
  [Fintype ι] [DecidableEq ι] [Nonempty ι] {f : Finset α → ℝ}
  {D : α → α → ℝ} {C β η : ℝ}

/-- Both estimates for the actual sum of transports in the disjoint intervals. -/
theorem layer_charge (hf : IsSubmodular f) (he : f ∅ = 0)
    (r : α ↪ δ) (r' : α ↪ δ') (hc : Chain P e)
    (hr : Consecutive r P e) (hr' : Consecutive r' P e) (A : Finset κ)
    (B : ∀ k, Finset (τ k)) (hswap : ∀ k ∈ A, BlockSwap r r' e k (B k))
    (hfixed : ∀ i ∉ A.biUnion (fun k => univ.map (e k)), ∀ j, r j < r i ↔ r' j < r' i)
    (q : α → ℝ) (hD : IsPseudometric D) (hη : 0 ≤ η)
    (horder : ∀ i j, r j < r i → r' i < r' j → q j - q i ≤ η * D i j)
    (v : ι → α → ℝ) (hC : 1 ≤ C)
    (hdom : ∀ i j, D i j ≤ C * univ.sup' univ_nonempty (fun a => |v a i - v a j|))
    (hβ : 0 ≤ β) (hrad : β ≤ (128 * C * (Fintype.card ι : ℝ) ^ 3)⁻¹) :
    let x := greedyOn r f univ
    let y := greedyOn r' f univ
    let J := ∑ a, centeredWidth f q (v a)
    let w := ∑ k ∈ A, W (fun i j => D (e k i) (e k j)) ((y ∘ e k) - (x ∘ e k))
    0 ≤ w ∧ loss f q y ≤ loss f q x + η * w ∧
      β * w ≤ 2 * (J + 2 * (Fintype.card ι : ℝ) * loss f q x) + loss f q x + loss f q y := by
  refine ⟨?_, layer_loss hf he r r' hc hr hr' A B hswap hfixed q hD hη horder,
    (greedy_layer hf he r r' hc hr hr' A q v D hD.nonneg hC hdom hβ hrad).2⟩
  refine sum_nonneg fun k _ => W_nonneg (fun i j => hD.nonneg _ _) ?_
  have htx := greedy_tight he r hr k
  have hty := greedy_tight he r' hr' k
  have hx := restricted_base (e k) (isBase_greedyOn r hf he) (hc.disjoint k) htx.1 htx.2
  have hy := restricted_base (e k) (isBase_greedyOn r' hf he) (hc.disjoint k) hty.1 hty.2
  simp only [Pi.sub_apply, sum_sub_distrib, hx.2, hy.2, sub_self]

/-- A layer can change the target rank type as well as the order. -/
theorem layer_step (hf : IsSubmodular f) (he : f ∅ = 0)
    (r : α ↪ δ) (r' : α ↪ δ') (hc : Chain P e)
    (hr : Consecutive r P e) (hr' : Consecutive r' P e) (A : Finset κ)
    (B : ∀ k, Finset (τ k)) (hswap : ∀ k ∈ A, BlockSwap r r' e k (B k))
    (hfixed : ∀ i ∉ A.biUnion (fun k => univ.map (e k)), ∀ j, r j < r i ↔ r' j < r' i)
    (q : α → ℝ) (hD : IsPseudometric D) (hη : 0 ≤ η)
    (horder : ∀ i j, r j < r i → r' i < r' j → q j - q i ≤ η * D i j)
    (v : ι → α → ℝ) (hC : 1 ≤ C)
    (hdom : ∀ i j, D i j ≤ C * univ.sup' univ_nonempty (fun a => |v a i - v a j|))
    (hβ : 0 ≤ β) (hrad : β ≤ (128 * C * (Fintype.card ι : ℝ) ^ 3)⁻¹) :
    Step β η (Fintype.card ι : ℝ) (∑ a, centeredWidth f q (v a))
      (loss f q (greedyOn r f univ)) (loss f q (greedyOn r' f univ)) := by
  exact ⟨_, layer_charge hf he r r' hc hr hr' A B hswap hfixed q hD hη horder v hC hdom hβ hrad⟩

end Exchange

variable {β η N J : ℝ} {m d : ℕ}

/-- Every prefix obeys the loss bound. The total cost uses the actual
supplied charges, so the result applies before cancellation between blocks. -/
theorem charge_bound (hβ : 0 < β) (hη : 0 ≤ η) (hN : 0 ≤ N) (hJ : 0 ≤ J)
    (hd : m ≤ d) (hsmall : 2 * ((d : ℝ) + 1) * (4 * N + 2) * η ≤ β)
    (x w : ℕ → ℝ) (hx : ∀ k ≤ m, 0 ≤ x k)
    (hs : ∀ k < m, x (k + 1) ≤ x k + η * w k ∧
      β * w k ≤ 2 * (J + 2 * N * x k) + x k + x (k + 1)) :
    (∀ k ≤ m, x k ≤ 2 * x 0 + J) ∧
      β * ∑ k ∈ range m, w k ≤ 2 * ((d : ℝ) + 1) * (4 * N + 2) * (x 0 + J) := by
  obtain ⟨p, hp, hmax⟩ := exists_max_image (range (m + 1)) x
    ⟨0, mem_range.mpr (Nat.succ_pos m)⟩
  have hpm : p ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hp)
  have htop (i : ℕ) (hi : i ≤ m) : x i ≤ x p :=
    hmax i (mem_range.mpr (Nat.lt_succ_iff.mpr hi))
  have hxp := hx p hpm
  have hcoef : 0 ≤ 4 * N + 2 := by positivity
  have hsum (n : ℕ) (hn : n ≤ m) :
      β * ∑ i ∈ range n, w i ≤ ((d : ℝ) + 1) * ((4 * N + 2) * (J + x p)) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _i ∈ range n, (4 * N + 2) * (J + x p) := by
        apply sum_le_sum
        intro i hi
        have him := (mem_range.mp hi).trans_le hn
        have hi' := htop i him.le
        have hi'' := htop (i + 1) him
        linarith only [(hs i him).2, hi', hi'', mul_le_mul_of_nonneg_left hi' hN,
          mul_nonneg hN hJ]
      _ ≤ _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr (hn.trans hd)).trans (le_add_of_nonneg_right zero_le_one))
          (mul_nonneg hcoef (add_nonneg hJ hxp))
  have hxinc : x p - x 0 ≤ η * ∑ i ∈ range p, w i := by
    rw [← sum_range_sub x p, mul_sum]
    refine sum_le_sum fun i hi => ?_
    linarith only [(hs i ((mem_range.mp hi).trans_le hpm)).1]
  have hbound : x p ≤ 2 * x 0 + J := by
    apply le_of_mul_le_mul_left _ hβ
    linarith only [mul_le_mul_of_nonneg_left hxinc hβ.le,
      mul_le_mul_of_nonneg_left (hsum p hpm) hη,
      mul_le_mul_of_nonneg_right hsmall (add_nonneg hJ hxp)]
  refine ⟨fun k hk => (htop k hk).trans hbound, (hsum m le_rfl).trans ?_⟩
  have hd0 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  linarith only [mul_le_mul_of_nonneg_left hbound (mul_nonneg hd0 hcoef)]

/-- The scalar interface obtained by forgetting the individual charges. -/
theorem step_prefix (hβ : 0 < β) (hη : 0 ≤ η) (hN : 0 ≤ N) (hJ : 0 ≤ J)
    (hd : m ≤ d) (hsmall : 2 * ((d : ℝ) + 1) * (4 * N + 2) * η ≤ β)
    (x : ℕ → ℝ) (hx : ∀ k ≤ m, 0 ≤ x k)
    (hs : ∀ k < m, Step β η N J (x k) (x (k + 1))) :
    ∀ k ≤ m, x k ≤ 2 * x 0 + J := by
  have hw (k : ℕ) : ∃ w : ℝ, k < m → x (k + 1) ≤ x k + η * w ∧
      β * w ≤ 2 * (J + 2 * N * x k) + x k + x (k + 1) := by
    by_cases hk : k < m
    · obtain ⟨w, _, hs'⟩ := hs k hk
      exact ⟨w, fun _ => hs'⟩
    · exact ⟨0, fun h => False.elim (hk h)⟩
  choose w hw using hw
  exact (charge_bound hβ hη hN hJ hd hsmall x w hx hw).1

/-- Starting at a maximizing order bounds the last loss by twice the
measured budget. The prefix estimate also gives the stronger factor one. -/
theorem step_bound (hβ : 0 < β) (hη : 0 ≤ η) (hN : 0 ≤ N) (hJ : 0 ≤ J)
    (hd : m ≤ d) (hsmall : 2 * ((d : ℝ) + 1) * (4 * N + 2) * η ≤ β)
    (x : ℕ → ℝ) (h0 : x 0 = 0) (hx : ∀ k ≤ m, 0 ≤ x k)
    (hs : ∀ k < m, Step β η N J (x k) (x (k + 1))) : x m ≤ 2 * J := by
  have h := step_prefix hβ hη hN hJ hd hsmall x hx hs m le_rfl
  linarith only [h, h0, hJ]

end SFM.Competitor
