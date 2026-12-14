module

public import JRP.Upper.Configs
public import JRP.Upper.Paid

/-!
# Compressing a calendar to release dates

Keep the distinct left endpoints of the windows. Each occupied date
moves to the last retained date weakly before it. Ranks preserve the
window inequalities, and the expansion map recovers a valid date from
any rank in the compressed window.
-/

@[expose] public section

namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {K T U : ℕ} {lo hi : ι → ℕ} {x : Table ι} {R : Finset ℕ}

private theorem prefix_subset {u v : ℕ} (R : Finset ℕ) (hu : u ≤ v) :
    R.filter (fun r => r ≤ u) ⊆ R.filter (fun r => r ≤ v) := by
  intro r hr
  obtain ⟨hr, hru⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨hr, hru.trans hu⟩

theorem ord_mono {u v : ℕ} (R : Finset ℕ) (hu : u ≤ v) :
    ordDay R u ≤ ordDay R v :=
  Nat.sub_le_sub_right (card_le_card (prefix_subset R hu)) 1

theorem ord_lt {t : ℕ} (h : R.Nonempty) : ordDay R t < R.card := by
  have hpos := card_pos.mpr h
  have hle := card_filter_le R (fun r => r ≤ t)
  unfold ordDay
  omega

/-- Once a retained date has been reached, each further retained date
strictly increases the zero-based rank. -/
private theorem ord_strict {l v r : ℕ} (hl : l ∈ R) (hlv : l ≤ v)
    (hr : r ∈ R) (hvr : v < r) : ordDay R v < ordDay R r := by
  have hp : 0 < (R.filter (fun t => t ≤ v)).card :=
    card_pos.mpr ⟨l, mem_filter.mpr ⟨hl, hlv⟩⟩
  have hs : R.filter (fun t => t ≤ v) ⊂ R.filter (fun t => t ≤ r) := by
    refine ⟨prefix_subset R hvr.le, ?_⟩
    intro h
    exact hvr.not_ge (mem_filter.mp (h (mem_filter.mpr ⟨hr, le_rfl⟩))).2
  have hlt := card_lt_card hs
  unfold ordDay
  omega

theorem actual_ok {l v k : ℕ} (hl : l ∈ R) (hlv : l ≤ v)
    (hk : ordDay R l ≤ k ∧ k ≤ ordDay R v) :
    l ≤ actual R k ∧ actual R k ≤ v ∧ actual R k ≤ R.sup id := by
  unfold actual
  refine ⟨le_sup (f := id) (mem_filter.mpr ⟨hl, hk.1⟩), Finset.sup_le ?_,
    Finset.sup_mono (filter_subset _ _)⟩
  intro r hr
  obtain ⟨hr, hle⟩ := mem_filter.mp hr
  change r ≤ v
  by_contra! hvr
  exact (ord_strict hl hlv hr hvr).not_ge (hle.trans hk.2)

theorem press_total {i : ι} (hR : R.Nonempty) (hU : R.card ≤ U) :
    total U (press T R x) i = total T x i := by
  unfold total mass press
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr ((ord_lt hR).trans_le hU))]

theorem press_legal {i : ι} (h : ∀ t < T, 0 < x t i → lo i ≤ t ∧ t ≤ hi i)
    {k : ℕ} (hp : 0 < press T R x k i) :
    ordDay R (lo i) ≤ k ∧ k ≤ ordDay R (hi i) := by
  unfold press at hp
  obtain ⟨t, ht, hne⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  split at hne
  · rename_i he
    obtain ⟨hl, hu⟩ := h t (mem_range.mp ht) (Nat.pos_of_ne_zero hne)
    rw [← he]
    exact ⟨ord_mono R hl, ord_mono R hu⟩
  · contradiction

/-- Trimming a row keeps precisely the first K units of mass. -/
private theorem trim_prefix (T K : ℕ) (x : Table ι) (i : ι) :
    total T (trim K x) i = min K (total T x i) := by
  induction T with
  | zero => simp [total, mass]
  | succ n ih =>
    simp only [total, mass, sum_range_succ, trim] at ih ⊢
    omega

theorem trim_total {i : ι} (h : K ≤ total T x i) :
    total T (trim K x) i = K := by
  rw [trim_prefix, min_eq_left h]

theorem trim_le (K : ℕ) (x : Table ι) (t : ℕ) (i : ι) : trim K x t i ≤ x t i :=
  min_le_left _ _

end
end JRP.Upper
