module

public import JRP.Upper.Combine
public import JRP.Upper.BlockPrice
public import JRP.Upper.BlockRows

/-!
Rounding on ancestor menus. At an internal call split h into two
nearly equal exponents. The three budgets in block_price suffice for
all interior subcalls together, the boundary subcall, and direct
orders. The number of units required increases by two per recursion.
-/

@[expose] public section
namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Type*}

private def MenuBound (ι : Type) [Fintype ι] [DecidableEq ι] (σ : Type*) (h K a : ℕ) : Prop :=
  ∀ {g : σ → Series ι} {x : Table ι} {A : Finset ι} {b : ι → ℕ}, (∀ p, Chrono (g p)) →
    (∀ i ∈ A, b i < 2^h) →
    (∀ i ∈ A, ∀ t < 2^h, 0 < x t i → Anc h (b i) t) →
    (∀ i ∈ A, a*K ≤ total (2^h) x i) →
    Serves (2^h) K g A (fun i => Anc h (b i)) (fun p => frac (2^h) (g p) x)

private theorem menu_base {K h : ℕ} (hK : 0 < K) (hh : h ≤ 1) : MenuBound ι σ h K 2 := by
  intro g x A b hg _ hs hx
  apply serves_column (x := x) hg
  intro i hi
  have hhx := hx i hi
  obtain ⟨t, ht, he⟩ : ∃ t < 2^h, K ≤ x t i := by
    by_contra! hn
    have hstrict : total (2^h) x i < ∑ _t ∈ range (2^h), K :=
      sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (Nat.two_pow_pos h).ne')
        (fun t ht => hn t (mem_range.mp ht))
    rw [sum_const, card_range, Nat.nsmul_eq_mul] at hstrict
    have h2 : 2^h ≤ 2 := (Nat.pow_le_pow_right (by omega) hh).trans (by decide)
    exact (not_lt_of_ge hhx) (hstrict.trans_le (Nat.mul_le_mul_right K h2))
  exact ⟨t, ht, hs i hi t ht (hK.trans_le he), he⟩

private theorem menu_step {u s K a : ℕ}
    (hf : MenuBound ι σ s K a) (he : MenuBound ι σ u K a) :
    MenuBound ι σ (u+s) K (a+2) := by
  intro g x A b hg hb hs hx
  let j (i : ι) := b i / 2^s
  have hj (i : ι) (hi : i ∈ A) : j i < 2^u := by
    rw [show j i = b i / 2^s from rfl, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← Nat.pow_add]
    exact hb i hi
  let y (k : ℕ) := prefixRes K (inside s x k)
  let z := suffixRes (2^u) K (border s x)
  let c := direct u s K x
  let B := A.filter (fun i => a*K ≤ total (2^s) (y (j i)) i)
  let C := A.filter (fun i => a*K ≤ total (2^u) z i)
  let D := A.filter (fun i => K ≤ c (j i) i)
  let Q (i : ι) := Anc (u+s) (b i)
  have hcover (i : ι) (hi : i ∈ A) : i ∈ B ∪ C ∨ i ∈ D := by
    rcases row_cases (hb i hi) (hs i hi) (hx i hi) with hd | hB | hC
    · exact .inr (mem_filter.mpr ⟨hi, hd⟩)
    · exact .inl (mem_union_left _ (mem_filter.mpr ⟨hi, hB⟩))
    · exact .inl (mem_union_right _ (mem_filter.mpr ⟨hi, hC⟩))
  let fineCost (k : ℕ) (p : σ) := frac (2^s) (localG s (g p) k) (y k)
  have hB : Serves (2^(u+s)) K g B Q (fun p => ∑ k ∈ range (2^u), fineCost k p) := by
    let W (k : ℕ) := B.filter (fun i => k = j i)
    apply serves_collect hg _ W fineCost
    · intro i hi
      exact ⟨j i, mem_range.mpr (hj i (mem_filter.mp hi).1), mem_filter.mpr ⟨hi, rfl⟩⟩
    intro k hk
    have hsub (i : ι) (hi : i ∈ W k) : i ∈ A := (mem_filter.mp (mem_filter.mp hi).1).1
    have hz (i : ι) (hi : i ∈ W k) : k = b i / 2^s := (mem_filter.mp hi).2
    apply serves_map (Q := fun i => Anc s (b i % 2^s)) (U := 2^s) hg (fun t => k*2^s + t)
    · apply hf (g := fun p => localG s (g p) k) (x := y k) (fun p => local_chrono (hg p) s k)
      · exact fun i _ => Nat.mod_lt (b i) (Nat.two_pow_pos s)
      · exact fun i hi t ht hp =>
          (fine_legal (mem_range.mp hk) ht (hs i (hsub i hi)) hp).2
      · intro i hi
        rw [show k = j i from hz i hi]
        exact (mem_filter.mp (mem_filter.mp hi).1).2
    · intro i hi t _ ha
      rw [hz i hi]
      have hl : Q i (b i / 2^s * 2^s + t) := anc_lift_fine ha
      exact ⟨anc_lt (hb i (hsub i hi)) hl, hl⟩
  have hC : Serves (2^(u+s)) K g C Q (fun p => frac (2^u) (edgeG s (g p)) z) := by
    apply serves_map (Q := fun i => Anc u (j i)) (U := 2^u) hg (bd s)
    · apply he (g := fun p => edgeG s (g p)) (fun p => edge_chrono (hg p) s)
      · exact fun i hi => hj i (mem_filter.mp hi).1
      · exact fun i hi _ ht hp => border_legal ht (hs i (mem_filter.mp hi).1) hp
      · exact fun i hi => (mem_filter.mp hi).2
    · intro i hi t _ ha
      have hl : Q i (bd s t) := anc_lift_boundary ha
      exact ⟨anc_lt (hb i (mem_filter.mp hi).1) hl, hl⟩
  have hD : Serves (2^(u+s)) K g D Q (fun p => frac (2^u) (edgeG s (g p)) c) := by
    apply serves_map (Q := fun i t => j i = t) (U := 2^u) hg (bd s)
    · apply serves_column (g := fun p => edgeG s (g p)) (fun p => edge_chrono (hg p) s)
      intro i hi
      exact ⟨_, hj i (mem_filter.mp hi).1, rfl, (mem_filter.mp hi).2⟩
    · intro i hi t _ ht
      subst t
      have hl : Q i (bd s (j i)) := anc_lift_boundary (anc_self u _)
      exact ⟨anc_lt (hb i (mem_filter.mp hi).1) hl, hl⟩
  have hh := serves_union (A := B ∪ C) hg hB hC fun _ h => mem_union.mp h
  exact (serves_union hg hh hD hcover).more (fun p => block_price (hg p) u s K x)

private theorem menu_bound {K : ℕ} (hK : 0 < K) (w h : ℕ) (hh : h ≤ 2^w) :
    MenuBound ι σ h K (2 + 2*w) := by
  induction w generalizing h with
  | zero => exact menu_base hK (by simpa using hh)
  | succ w ih =>
    rw [Nat.pow_succ] at hh
    let u := h - h/2
    let s := h/2
    have h1 : s ≤ 2^w := by omega
    have h2 : u ≤ 2^w := by omega
    have h3 : u+s = h := by omega
    rw [Nat.mul_succ, ← Nat.add_assoc, ← h3]
    intro g x A b
    exact menu_step (ih s h1) (ih u h2)

theorem ancestor_round {w h K : ℕ} {g : σ → Series ι} {x : Table ι} {A : Finset ι} {b : ι → ℕ}
    (hg : ∀ p, Chrono (g p)) (hK : 0 < K) (hh : h ≤ 2^w) (hb : ∀ i ∈ A, b i < 2^h)
    (hs : ∀ i ∈ A, ∀ t < 2^h, 0 < x t i → Anc h (b i) t)
    (hx : ∀ i ∈ A, (2 + 2*w)*K ≤ total (2^h) x i) :
    Serves (2^h) K g A (fun i => Anc h (b i)) (fun p => frac (2^h) (g p) x) :=
  menu_bound hK w h hh hg hb hs hx

end
end JRP.Upper
