module

public import SFM.Transport

/-!
# Loss and transport on disjoint ordered intervals

For a base tight at both ends of each interval, the residual on a threshold
set of the minor is bounded by an increment of the residual on global
prefixes intersected with that set. These increments telescope across
disjoint intervals, including when there are gaps. Integrating with common
thresholds gives the corresponding inequality for losses.

An interval may have its own finite label type, embedded into the ground
set. Its two endpoint sets must be prefixes of each order considered.
The two orders can differ arbitrarily inside a common interval.
-/

@[expose] public section

namespace SFM.Intervals

open Finset SignBase Widths Greedy Lovasz Transport

variable {α σ κ : Type*} [DecidableEq α]

private theorem tight_mono {h : Finset α → ℝ} (hs : IsSubmodular h) (hn : ∀ T, 0 ≤ h T)
    {A B : Finset α} (hA : h A = 0) (hAB : A ⊆ B) (X : Finset α) :
    h (X ∩ A) ≤ h (X ∩ B) := by
  have hsub := hs (X ∩ B) A
  rw [inter_assoc, inter_eq_right.mpr hAB, hA] at hsub
  linarith only [hsub, hn ((X ∩ B) ∪ A)]

private theorem tight_difference {h : Finset α → ℝ} (hs : IsSubmodular h)
    {P : Finset α} (hP : h P = 0) (S X : Finset α) :
    h (P ∪ X ∩ S) + h (X ∩ P) ≤ h (X ∩ (P ∪ S)) := by
  have hsub := hs (X ∩ (P ∪ S)) P
  have hu : X ∩ (P ∪ S) ∪ P = P ∪ X ∩ S := by
    rw [inter_union_distrib_left, union_comm, ← union_assoc, union_eq_left.mpr inter_subset_right]
  rw [hu, inter_assoc, inter_eq_right.mpr subset_union_left, hP, add_zero] at hsub
  exact hsub

variable [LinearOrder κ]

private theorem sum_blocks {h : Finset α → ℝ} (hs : IsSubmodular h) (hn : ∀ T, 0 ≤ h T)
    (P S : κ → Finset α) (hchain : ∀ i j, i < j → P i ∪ S i ⊆ P j)
    (htight : ∀ i, h (P i) = 0 ∧ h (P i ∪ S i) = 0) (X : Finset α)
    (A : Finset κ) (U : Finset α) (hU : ∀ i ∈ A, P i ∪ S i ⊆ U) :
    ∑ i ∈ A, h (P i ∪ X ∩ S i) ≤ h (X ∩ U) := by
  induction A using Finset.induction_on_max generalizing U with
  | empty => simpa using hn (X ∩ U)
  | insert i A hmax ih =>
    have hni : i ∉ A := fun hi => lt_irrefl _ (hmax i hi)
    rw [sum_insert hni]
    have hprev := ih (P i) fun j hj => hchain j i (hmax j hj)
    exact (add_le_add le_rfl hprev).trans ((tight_difference hs (htight i).1 (S i) X).trans
      (tight_mono hs hn (htight i).2 (hU i (mem_insert_self _ _)) X))

variable [Fintype α] [Fintype σ] {f : Finset α → ℝ} {x : α → ℝ}

omit [Fintype α] in
private theorem residual_minor (e : σ ↪ α) {P : Finset α}
    (hd : Disjoint P (univ.map e)) (hP : Widths.residual f x P = 0) (T : Finset σ) :
    Widths.residual (minor e f P) (x ∘ e) T = Widths.residual f x (P ∪ T.map e) := by
  have hdT := disjoint_of_subset_right (map_subset_map.mpr (subset_univ T)) hd
  simp only [Widths.residual, minor, Function.comp_apply, sum_union hdT, sum_map] at hP ⊢
  linarith only [hP]

/-- An interval whose two endpoints are tight inherits a base. -/
theorem restricted_base (e : σ ↪ α) {P : Finset α} (hx : IsBase f x)
    (hd : Disjoint P (univ.map e)) (hP : Widths.residual f x P = 0)
    (hS : Widths.residual f x (P ∪ univ.map e) = 0) :
    IsBase (minor e f P) (x ∘ e) := by
  constructor
  · intro T
    apply sub_nonneg.mp
    rw [← Widths.residual, residual_minor e hd hP]
    exact residual_nonneg hx _
  · exact (sub_eq_zero.mp ((residual_minor e hd hP univ).trans hS)).symm

private theorem map_upper (e : σ ↪ α) (q : α → ℝ) (t : ℝ) :
    (upperSet (q ∘ e) t).map e = upperSet q t ∩ univ.map e := by
  ext i
  simp only [mem_map, mem_upperSet, mem_inter, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨hj, j, rfl⟩
  · rintro ⟨hi, j, rfl⟩
    exact ⟨j, hi, rfl⟩

private theorem loss_layers (he : f ∅ = 0) (hx : IsBase f x)
    (q : α → ℝ) (R : Finset ℝ) {m : ℝ}
    (hm : m ∈ R) (hlo : ∀ i, m ≤ q i) (hR : ∀ i, q i ∈ R) :
    loss f q x = ∑ t ∈ R with m < t,
      levelGap R t * Widths.residual f x (upperSet q t) := by
  have h0 : Widths.residual f x ∅ = 0 := by simp [Widths.residual, he]
  rw [loss, ← lovasz_residual, common_levels h0 q R hm hlo hR, residual_univ hx,
    mul_zero, zero_add]

variable {τ : κ → Type*} [∀ k, Fintype (τ k)]
  {P : κ → Finset α} {e : ∀ k, τ k ↪ α}

/-- The prefix excludes its interval. Each earlier interval, including its
prefix, lies in each later prefix. The intervals need not cover the ground. -/
structure Chain (P : κ → Finset α) (e : ∀ k, τ k ↪ α) : Prop where
  disjoint (k : κ) : Disjoint (P k) (univ.map (e k))
  ordered (k l : κ) : k < l → P k ∪ univ.map (e k) ⊆ P l

/-- The base is tight both before and after each interval. -/
def Tight (P : κ → Finset α) (e : ∀ k, τ k ↪ α) (f : Finset α → ℝ) (x : α → ℝ) : Prop :=
  ∀ k, Widths.residual f x (P k) = 0 ∧
    Widths.residual f x (P k ∪ univ.map (e k)) = 0

variable {δ : Type*} [LinearOrder δ]

/-- The interval starts immediately after its prefix and ends at another
prefix of the rank order. This permits any order inside the interval. -/
def Consecutive (r : α ↪ δ) (P : κ → Finset α) (e : ∀ k, τ k ↪ α) : Prop :=
  ∀ k, (∀ i ∈ P k, ∀ j, r j < r i → j ∈ P k) ∧
    (∀ i ∈ P k ∪ univ.map (e k), ∀ j, r j < r i → j ∈ P k ∪ univ.map (e k))

omit [LinearOrder κ] in
theorem greedy_tight (he : f ∅ = 0) (r : α ↪ δ) (hr : Consecutive r P e) :
    Tight P e f (greedyOn r f univ) := by
  intro k
  constructor
  · rw [Widths.residual, greedyOn_prefix r f (hr k).1, he, sub_zero, sub_self]
  · rw [Widths.residual, greedyOn_prefix r f (hr k).2, he, sub_zero, sub_self]

variable [∀ k, DecidableEq (τ k)]

/-- The sum of all local losses is controlled by the global loss at the
same scores. Only tightness of the interval endpoints is required. -/
theorem local_losses (hf : IsSubmodular f) (he : f ∅ = 0) (hx : IsBase f x)
    (hc : Chain P e) (ht : Tight P e f x) (A : Finset κ) (q : α → ℝ) :
    ∑ k ∈ A, loss (minor (e k) f (P k)) (q ∘ e k) (x ∘ e k) ≤ loss f q x := by
  let R := insert 0 (levels q)
  have hn : R.Nonempty := ⟨0, mem_insert_self _ _⟩
  let m := R.min' hn
  have hm : m ∈ R := min'_mem _ hn
  have hR (i : α) : q i ∈ R := mem_insert_of_mem (mem_levels q i)
  have hlo (i : α) : m ≤ q i := min'_le R _ (hR i)
  have hlocal (k : κ) : loss (minor (e k) f (P k)) (q ∘ e k) (x ∘ e k) =
      ∑ t ∈ R with m < t, levelGap R t *
        Widths.residual f x (P k ∪ upperSet q t ∩ univ.map (e k)) := by
    have hb := restricted_base (e k) hx (hc.disjoint k) (ht k).1 (ht k).2
    rw [loss_layers (minor_empty _ _ _) hb (q ∘ e k) R hm
      (fun i => hlo (e k i)) (fun i => hR (e k i))]
    simp_rw [residual_minor (e k) (hc.disjoint k) (ht k).1, map_upper]
  rw [loss_layers he hx q R hm hlo hR]
  simp_rw [hlocal]
  rw [sum_comm]
  apply sum_le_sum
  intro t _
  rw [← mul_sum]
  have h := sum_blocks (submodular_residual hf x) (residual_nonneg hx) P
    (fun k => univ.map (e k)) hc.ordered ht (upperSet q t) A univ
    (fun _ _ => subset_univ _)
  rw [inter_univ] at h
  exact mul_le_mul_of_nonneg_left h (levelGap_nonneg _ _)

/-! ### Widths at a common center -/

omit [DecidableEq α] in
private theorem loss_pair (f : Finset α → ℝ) (x q v : α → ℝ) :
    loss f (q + v) x + loss f (q - v) x = centeredWidth f q v + 2 * loss f q x := by
  unfold loss centeredWidth
  simp only [Pi.add_apply, Pi.sub_apply, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  ring

private theorem local_width (hf : IsSubmodular f) (he : f ∅ = 0) (hx : IsBase f x)
    (hc : Chain P e) (ht : Tight P e f x) (A : Finset κ) (q v : α → ℝ) :
    ∑ k ∈ A, centeredWidth (minor (e k) f (P k)) (q ∘ e k) (v ∘ e k) ≤
      centeredWidth f q v + 2 * loss f q x := by
  calc
    _ ≤ ∑ k ∈ A, (loss (minor (e k) f (P k)) ((q + v) ∘ e k) (x ∘ e k) +
        loss (minor (e k) f (P k)) ((q - v) ∘ e k) (x ∘ e k)) := by
      apply sum_le_sum
      intro k _
      have hb := restricted_base (e k) hx (hc.disjoint k) (ht k).1 (ht k).2
      have hn : 0 ≤ loss (minor (e k) f (P k)) (q ∘ e k) (x ∘ e k) :=
        sub_nonneg.mpr (dot_le_lovasz hb _)
      exact (le_add_of_nonneg_right (mul_nonneg two_pos.le hn)).trans_eq
        (loss_pair _ (x ∘ e k) (q ∘ e k) (v ∘ e k)).symm
    _ ≤ _ := by
      rw [sum_add_distrib, ← loss_pair]
      exact add_le_add (local_losses hf he hx hc ht A (q + v))
        (local_losses hf he hx hc ht A (q - v))

variable {ι : Type*} [Fintype ι]

/-- Measure a common family of fields in all the intervals. The only
additional term is twice the global loss per field. -/
theorem local_widths (hf : IsSubmodular f) (he : f ∅ = 0) (hx : IsBase f x)
    (hc : Chain P e) (ht : Tight P e f x) (A : Finset κ)
    (q : α → ℝ) (v : ι → α → ℝ) :
    ∑ k ∈ A, ∑ a, centeredWidth (minor (e k) f (P k)) (q ∘ e k) (v a ∘ e k) ≤
      (∑ a, centeredWidth f q (v a)) + 2 * (Fintype.card ι : ℝ) * loss f q x := by
  rw [sum_comm]
  refine (sum_le_sum fun a _ => local_width hf he hx hc ht A q (v a)).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  ring

/-! ### Transport on a simultaneous layer -/

variable [DecidableEq ι] [Nonempty ι] {C β : ℝ} {y : α → ℝ}

private theorem pair_transport (hf : IsSubmodular f) (he : f ∅ = 0)
    (hx : IsBase f x) (hy : IsBase f y) (q : α → ℝ) (v : ι → α → ℝ)
    (D : α → α → ℝ) (hD : ∀ i j, 0 ≤ D i j) (hC : 1 ≤ C)
    (hdom : ∀ i j, D i j ≤ C * univ.sup' univ_nonempty (fun a => |v a i - v a j|))
    (hβ : 0 ≤ β) (hrad : β ≤ (128 * C * (Fintype.card ι : ℝ) ^ 3)⁻¹) :
    β * W D (y - x) ≤ 2 * (∑ a, centeredWidth f q (v a)) + loss f q x + loss f q y := by
  obtain ⟨g, hg, hq⟩ := (lovasz_isGreatest_base hf he q).1
  have htestx := Transport.test hf he hg hq hx v hD hC hdom hβ hrad
  have htesty := Transport.test hf he hg hq hy v hD hC hdom hβ hrad
  have hy0 : ∑ i, (y - g) i = 0 := by simp [sum_sub_distrib, hy.2, hg.2]
  have hx0 : ∑ i, (x - g) i = 0 := by simp [sum_sub_distrib, hx.2, hg.2]
  have htri := W_sub_le_add hD hy0 hx0
  rw [sub_sub_sub_cancel_right] at htri
  linarith only [htestx, htesty, mul_le_mul_of_nonneg_left htri hβ]

/-- Sum of the transport costs inside each interval, before cancellation
between intervals. The two bases may differ arbitrarily inside the intervals. -/
theorem layer_transport (hf : IsSubmodular f) (he : f ∅ = 0)
    (hx : IsBase f x) (hy : IsBase f y)
    (hc : Chain P e) (htx : Tight P e f x) (hty : Tight P e f y) (A : Finset κ)
    (q : α → ℝ) (v : ι → α → ℝ) (D : α → α → ℝ) (hD : ∀ i j, 0 ≤ D i j) (hC : 1 ≤ C)
    (hdom : ∀ i j, D i j ≤ C * univ.sup' univ_nonempty (fun a => |v a i - v a j|))
    (hβ : 0 ≤ β) (hrad : β ≤ (128 * C * (Fintype.card ι : ℝ) ^ 3)⁻¹) :
    β * (∑ k ∈ A, W (fun i j => D (e k i) (e k j)) ((y ∘ e k) - (x ∘ e k))) ≤
      2 * ((∑ a, centeredWidth f q (v a)) + 2 * (Fintype.card ι : ℝ) * loss f q x) +
        loss f q x + loss f q y := by
  rw [mul_sum]
  calc
    _ ≤ ∑ k ∈ A, (2 * (∑ a, centeredWidth (minor (e k) f (P k)) (q ∘ e k) (v a ∘ e k)) +
        loss (minor (e k) f (P k)) (q ∘ e k) (x ∘ e k) +
        loss (minor (e k) f (P k)) (q ∘ e k) (y ∘ e k)) := by
      apply sum_le_sum
      intro k _
      exact pair_transport (minor_submodular _ hf _) (minor_empty _ _ _)
        (restricted_base (e k) hx (hc.disjoint k) (htx k).1 (htx k).2)
        (restricted_base (e k) hy (hc.disjoint k) (hty k).1 (hty k).2)
        (q ∘ e k) (fun a => v a ∘ e k) (fun i j => D (e k i) (e k j))
        (fun i j => hD _ _) hC (fun i j => hdom _ _) hβ hrad
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (local_widths hf he hx hc htx A q v) two_pos.le)
        (local_losses hf he hx hc htx A q)) (local_losses hf he hy hc hty A q)

/-- The layer estimates for two orders, expressed directly in terms of their
greedy vectors. Matching endpoint sets discharge both tightness assumptions. -/
theorem greedy_layer {δ' : Type*} [LinearOrder δ'] (hf : IsSubmodular f) (he : f ∅ = 0)
    (r : α ↪ δ) (r' : α ↪ δ') (hc : Chain P e)
    (hr : Consecutive r P e) (hr' : Consecutive r' P e) (A : Finset κ)
    (q : α → ℝ) (v : ι → α → ℝ) (D : α → α → ℝ) (hD : ∀ i j, 0 ≤ D i j) (hC : 1 ≤ C)
    (hdom : ∀ i j, D i j ≤ C * univ.sup' univ_nonempty (fun a => |v a i - v a j|))
    (hβ : 0 ≤ β) (hrad : β ≤ (128 * C * (Fintype.card ι : ℝ) ^ 3)⁻¹) :
    let x := greedyOn r f univ
    let y := greedyOn r' f univ
    let B := ∑ a, centeredWidth f q (v a)
    (∑ k ∈ A, ∑ a, centeredWidth (minor (e k) f (P k)) (q ∘ e k) (v a ∘ e k)) ≤
        B + 2 * (Fintype.card ι : ℝ) * loss f q x ∧
      β * (∑ k ∈ A, W (fun i j => D (e k i) (e k j)) ((y ∘ e k) - (x ∘ e k))) ≤
        2 * (B + 2 * (Fintype.card ι : ℝ) * loss f q x) + loss f q x + loss f q y := by
  have hx := isBase_greedyOn r hf he
  have hy := isBase_greedyOn r' hf he
  have htx := greedy_tight he r hr
  have hty := greedy_tight he r' hr'
  exact ⟨local_widths hf he hx hc htx A q v,
    layer_transport hf he hx hy hc htx hty A q v D hD hC hdom hβ hrad⟩

end SFM.Intervals
