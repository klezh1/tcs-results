module

public import JRP.Upper.Paths
public import JRP.Upper.Group

/-!
Bounding the price of a depth calendar. Each group takes a restriction
of its parent's emitted vector. There are two possible children and at
most two endpoint choices per child.
-/

@[expose] public section

namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {h d : ℕ} {m : ι → ℕ} {side : ι → Bool}

/-- A leaf uses its own index at the last depth. -/
private def parent (h d : ℕ) (k : Key) : ℕ :=
  if d < h then k.1 / 2 else k.1

private theorem parent_label (hd : d ≤ h) (m : ι → ℕ) (side : ι → Bool) (i : ι) :
    parent h d (label h m side d i) = idx h d (m i) := by
  rcases lt_or_eq_of_le hd with hlt | rfl
  · simp only [parent, label, ite_eq_left hlt]
    rcases idx_child hlt (m i) with hp | hp <;> omega
  · simp [parent, label, idx, width]

private theorem left_before_site (hd : d ≤ h) (t : ℕ) :
    left h (d+1) (idx h (d+1) t) ≤ site h d (idx h d t) := by
  rcases lt_or_eq_of_le hd with hlt | rfl
  · rw [site, ite_eq_left hlt]
    rcases idx_child hlt t with hl | hr
    · rw [hl, left_child hlt]
      exact cut_ge hlt _
    · rw [hr]
      exact le_rfl
  · simp [site, left, idx, width]

variable [Fintype ι]

/-- The parent index, parity of the child index and endpoint bit recover
the group key. This bounds the number of charges to every parent. -/
private theorem key_bound (hd : d ≤ h) (hm : ∀ i, m i < 2^h)
    {bits : Finset Bool} (hb : ∀ i, side i ∈ bits) (F : ℕ → ℕ) :
    (∑ k ∈ univ.image (label h m side d), F (parent h d k)) ≤
      (2 * bits.card) * ∑ c ∈ range (2^d), F c := by
  let enc := fun k : Key => (parent h d k, (k.1 % 2, k.2))
  calc
    _ ≤ ∑ p ∈ range (2^d) ×ˢ (range 2 ×ˢ bits), F p.1 := by
      refine sum_le_sum_of_injOn enc ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
      · intro k _ k' _ he
        simp only [enc, Prod.mk.injEq] at he
        refine Prod.ext ?_ he.2.2
        have hp := he.1
        have hr := he.2.1
        unfold parent at hp
        split at hp <;> omega
      · apply image_subset_iff.mpr
        intro k hk
        obtain ⟨i, _, rfl⟩ := mem_image.mp hk
        refine mem_product.mpr ⟨mem_range.mpr ?_, mem_product.mpr
          ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), hb i⟩⟩
        simpa only [enc, parent_label hd] using idx_lt hd (hm i)
    _ = _ := by
      simp only [sum_product_right, sum_const, card_product, card_range, Nat.nsmul_eq_mul]

variable [DecidableEq ι] {g : Series ι}

/-- A masked group uses only one parent vector. For variable prices we
use its left endpoint, which is no later than the emission site. -/
private theorem level_price (hg : Chrono g) (hd : d ≤ h) (hm : ∀ i, m i < 2^h)
    {bits : Finset Bool} (hb : ∀ i, side i ∈ bits)
    (hs : (∀ i, side i = false) ∨ (∀ s t, g s = g t))
    (E : ℕ → Vec ι) (v : Vec ι) (hv : ∀ i, v i ≤ E (idx h d (m i)) i) :
    lov (grouped h g m side d) v ≤
      (2 * bits.card) * ∑ c ∈ range (2^d), lov (g (site h d c)) (E c) := by
  rw [grouped_lov hg]
  refine le_trans ?_ (key_bound hd hm hb (fun c => lov (g (site h d c)) (E c)))
  refine sum_le_sum fun k hk => ?_
  calc
    _ ≤ lov (g (dest h d k)) (E (parent h d k)) := by
      apply lov_mono (hg.ok _)
      intro i
      unfold mask
      split
      · rename_i hi
        rw [← hi, parent_label hd]
        exact hv i
      · exact Nat.zero_le _
    _ ≤ lov (g (site h d (parent h d k))) (E (parent h d k)) := by
      rcases hs with hs | hs
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hk
        apply lov_earlier hg
        rw [parent_label hd]
        simpa [dest, label, hs] using left_before_site hd (m i)
      · rw [hs (dest h d k) (site h d (parent h d k))]

private theorem routed_price (hg : Chrono g) {U : ℕ} (hU : h+1 ≤ U)
    (K : ℕ) (x : Table ι) (m : ι → ℕ) (side : ι → Bool) (bits : Finset Bool)
    (hm : ∀ i, m i < 2^h) (hb : ∀ i, side i ∈ bits)
    (hs : (∀ i, side i = false) ∨ (∀ s t, g s = g t))
    (y : Table ι) (hy : ∀ d i, y d i ≤ depthX h K x m d i) :
    frac U (grouped h g m side) y ≤ 2 * bits.card * 2 * frac (2^h) g x := by
  calc
    _ = ∑ d ∈ range (h+1), lov (grouped h g m side d) (y d) := by
      symm
      apply sum_subset (range_mono hU)
      intro d _ hd
      have hgt : ¬d ≤ h := fun he => hd (mem_range.mpr (Nat.lt_succ_of_le he))
      have hyz : y d = 0 := by
        funext i
        apply Nat.eq_zero_of_le_zero
        simpa only [depthX, ite_eq_right hgt, Pi.zero_apply] using hy d i
      simp [hyz, lov, height]
    _ ≤ ∑ d ∈ range (h+1), (2 * bits.card) *
          ∑ c ∈ range (2^d), lov (g (site h d c)) (emit h K (times 2 x) d c) := by
      apply sum_le_sum
      intro d hd
      have hdh := Nat.le_of_lt_succ (mem_range.mp hd)
      refine level_price hg hdh hm hb hs (emit h K (times 2 x) d) (y d) ?_
      intro i
      simpa only [depthX, ite_eq_left hdh, traced] using hy d i
    _ ≤ (2 * bits.card) * frac (2^h) g (times 2 x) := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (tree_price hg h K _)
    _ = _ := by rw [frac_times hg, ← mul_assoc]

/-- The full depth calendar charges at most four groups per emission
after doubling the input. -/
theorem depth_price {f : Rate ι} (hf : OK f) {U : ℕ} (hU : h+1 ≤ U)
    (K : ℕ) (x : Table ι) (m : ι → ℕ) (side : ι → Bool)
    (hm : ∀ i, m i < 2^h) :
    frac U (grouped h (fun _ => f) m side) (depthX h K x m) ≤
      8 * frac (2^h) (fun _ => f) x := by
  have bound := routed_price (chrono_const hf) hU K x m side univ hm (fun _ => mem_univ _)
    (Or.inr fun _ _ => rfl) (depthX h K x m) (fun _ _ => le_rfl)
  rw [card_univ, Fintype.card_bool] at bound
  exact bound

/-- Retaining only the left endpoint bit halves the group count. -/
theorem light_price (hg : Chrono g) {U : ℕ} (hU : h+1 ≤ U)
    (K : ℕ) (x : Table ι) (m : ι → ℕ) (hm : ∀ i, m i < 2^h) :
    frac U (grouped h g m (fun _ => false)) (lightX h K x m) ≤ 4 * frac (2^h) g x := by
  have hy (d : ℕ) (i : ι) : lightX h K x m d i ≤ depthX h K x m d i := by
    unfold lightX mask
    split
    · exact le_rfl
    · exact Nat.zero_le _
  have bound := routed_price hg hU K x m (fun _ => false) {false} hm
    (fun _ => mem_singleton_self _) (Or.inl fun _ => rfl) (lightX h K x m) hy
  rw [card_singleton] at bound
  exact bound

end
end JRP.Upper
