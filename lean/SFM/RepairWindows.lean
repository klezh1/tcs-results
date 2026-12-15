module

public import SFM.RepairBatch

/-!
# Width-weighted count of all enlarged windows hit by a trace

Work in lattice units. Window j starts at jh. Enlargement r may include
both boundary sites. Tracing a pin, crossing a boundary or rekeying a
stationary point is therefore charged on every side on which it occurs.

For a segment of length D, the number of touched windows times h is
at most D + 5h. Map each touched window injectively to its h original
integer sites. All these sites lie in the segment padded by 2h.
-/

@[expose] public section
namespace SFM.Repair

open Finset
open scoped Classical
noncomputable section

variable {α ι K : Type*}

def window (h r j : ℕ) : Band := ⟨j * h - r, j * h + h + r, by omega⟩

theorem mem_window {h r j t : ℕ} : t ∈ (window h r j).sites ↔
    j * h - r ≤ t ∧ t ≤ j * h + h + r := mem_Icc

theorem window_size {h r : ℕ} (hh : 0 < h) (hr : r ≤ h) (j : ℕ) :
    (window h r j).sites.card ≤ 4 * h := by
  simp only [window, Band.sites, Nat.card_Icc]
  omega

def affected (J : Finset ℕ) (h r : ℕ) (T : Finset ℕ) :=
  J.filter fun j => ¬ Disjoint (window h r j).sites T

theorem mem_affected {J : Finset ℕ} {h r j : ℕ} {T : Finset ℕ} :
    j ∈ affected J h r T ↔ j ∈ J ∧ ∃ t ∈ (window h r j).sites, t ∈ T := by
  simp only [affected, mem_filter, not_disjoint_iff]

private theorem block_lt {h i j k l : ℕ} (hij : i < j) (hk : k < h) :
    i * h + k < j * h + l := by
  have hn := Nat.mul_le_mul_right h (show i + 1 ≤ j from hij)
  rw [Nat.succ_mul] at hn
  omega

theorem width_hit (J : Finset ℕ) {h r : ℕ} (hh : 0 < h) (hr : r ≤ h) (a b : ℕ) :
    (affected J h r (segment a b)).card * h ≤ displacement a b + 5 * h := by
  let U := affected J h r (segment a b)
  let V := Icc (min a b - 2 * h) (max a b + 2 * h)
  let f (x : ℕ × ℕ) := x.1 * h + x.2
  have hm : Set.MapsTo f ↑(U ×ˢ range h) ↑V := by
    rintro ⟨j, k⟩ hx
    obtain ⟨hj, hk⟩ := mem_product.mp hx
    obtain ⟨_, t, ht, hab⟩ := mem_affected.mp hj
    rw [mem_window] at ht
    rw [mem_segment] at hab
    rw [mem_range] at hk
    dsimp only at ht hk
    change j * h + k ∈ V
    exact mem_Icc.mpr (by omega)
  have hi : Set.InjOn f ↑(U ×ˢ range h) := by
    rintro ⟨i, k⟩ hx ⟨j, l⟩ hy he
    have hk := mem_range.mp (mem_product.mp hx).2
    have hl := mem_range.mp (mem_product.mp hy).2
    change i * h + k = j * h + l at he
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact False.elim ((block_lt hlt hk).ne he)
    · subst j
      exact Prod.ext rfl (Nat.add_left_cancel he)
    · exact False.elim ((block_lt hgt hl).ne he.symm)
  have hcard := card_le_card_of_injOn f hm hi
  simp only [card_product, card_range, V, Nat.card_Icc] at hcard
  exact hcard.trans (by unfold displacement; omega)

theorem affected_biUnion (J : Finset ℕ) (h r : ℕ) (Z : Finset ι) (T : ι → Finset ℕ) :
    affected J h r (Z.biUnion T) = Z.biUnion fun i => affected J h r (T i) := by
  ext j
  constructor
  · intro hj
    obtain ⟨hj', t, ht, hm⟩ := mem_affected.mp hj
    obtain ⟨i, hi, hi'⟩ := mem_biUnion.mp hm
    exact mem_biUnion.mpr ⟨i, hi, mem_affected.mpr ⟨hj', t, ht, hi'⟩⟩
  · intro hj
    obtain ⟨i, hi, hm⟩ := mem_biUnion.mp hj
    obtain ⟨hj', t, ht, hi'⟩ := mem_affected.mp hm
    exact mem_affected.mpr ⟨hj', t, ht, mem_biUnion.mpr ⟨i, hi, hi'⟩⟩

theorem width_cover (J : Finset ℕ) {h r : ℕ} (hh : 0 < h) (hr : r ≤ h)
    (Z : Finset ι) (a b : ι → ℕ) :
    (affected J h r (Z.biUnion fun i => segment (a i) (b i))).card * h ≤
      ∑ i ∈ Z, (displacement (a i) (b i) + 5 * h) := by
  rw [affected_biUnion]
  refine (Nat.mul_le_mul_right h card_biUnion_le).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun i _ => width_hit J hh hr _ _

theorem width_cover_le (J : Finset ℕ) {h r D : ℕ} (hh : 0 < h) (hr : r ≤ h)
    (Z : Finset ι) (a b : ι → ℕ) (hd : ∀ i ∈ Z, displacement (a i) (b i) ≤ D) :
    (affected J h r (Z.biUnion fun i => segment (a i) (b i))).card * h ≤
      Z.card * (D + 5 * h) := by
  refine (width_cover J hh hr Z a b).trans ?_
  simpa only [nsmul_eq_mul, Nat.cast_id] using
    sum_le_card_nsmul Z (fun i => displacement (a i) (b i) + 5 * h) (D + 5 * h)
      (fun i hi => Nat.add_le_add_right (hd i hi) _)

/-- Parity prevents overlap even when the two boundaries are included,
provided the enlargement is strictly less than half the period. -/
theorem hit_same_parity {h r i j t : ℕ} (hr : 2 * r < h) (hp : i % 2 = j % 2)
    (hi : t ∈ (window h r i).sites) (hj : t ∈ (window h r j).sites) : i = j := by
  rw [mem_window] at hi hj
  have near {a b : ℕ} (ha : t ≤ a * h + h + r) (hb : b * h - r ≤ t) : b < a + 2 := by
    by_contra! hn
    have h₂ := Nat.mul_le_mul_right h hn
    rw [Nat.add_mul] at h₂
    omega
  have h₁ := near hi.2 hj.1
  have h₂ := near hj.2 hi.1
  omega

theorem site_hits (J : Finset ℕ) {h r : ℕ} (hr : 2 * r < h) (t : ℕ) :
    (J.filter fun j => t ∈ (window h r j).sites).card ≤ 2 := by
  have hc := card_le_card_of_injOn (s := J.filter fun j => t ∈ (window h r j).sites)
    (t := range 2) (fun j => j % 2)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide)))
    (fun _ hi _ hj hp => hit_same_parity hr hp (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  exact hc.trans_eq (card_range _)

def localSet (Z : Finset α) (p : α → ℕ) (B : Band) : Finset α :=
  Z.filter fun i => p i ∈ B.sites

/-- Charge any occupied positions or supported labels with multiplicity
at most two. No division by the number of occupants of a tie is used. -/
theorem sum_localSet (J : Finset ℕ) {h r : ℕ} (hr : 2 * r < h)
    (Z : Finset α) (p : α → ℕ) :
    ∑ j ∈ J, (localSet Z p (window h r j)).card ≤ 2 * Z.card := by
  have he : ∑ j ∈ J, (localSet Z p (window h r j)).card =
      ∑ i ∈ Z, (J.filter fun j => p i ∈ (window h r j).sites).card := by
    simp only [localSet, card_filter]
    rw [sum_comm]
  rw [he, Nat.mul_comm]
  simpa only [nsmul_eq_mul, Nat.cast_id] using
    sum_le_card_nsmul Z _ 2 (fun i _ => site_hits J hr (p i))

theorem window_occupied (Z : Finset α) (p : α → ℕ) {h r : ℕ}
    (hh : 0 < h) (hr : r ≤ h) (j : ℕ) :
    ((localSet Z p (window h r j)).image p).card ≤ 4 * h := by
  refine (card_le_card ?_).trans (window_size hh hr j)
  exact image_subset_iff.mpr fun _ hi => (mem_filter.mp hi).2

end
end SFM.Repair
