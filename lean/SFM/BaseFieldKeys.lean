module

public import SFM.BaseFieldCrossing
public import Mathlib.Data.Finset.Sort

/-!
# The stable list of runs

The public order uses two integer keys. The same descending list of
possible keys can be used in every node of the merge tree, with empty
runs suppressed when installing a pilot. This avoids any tie convention
depending on the measured function.
-/

@[expose] public section
namespace SFM.BaseField.Slots
open Finset
noncomputable section

variable {B Z : Type} [Fintype B] [DecidableEq B] [Fintype Z]
  {N : ℕ} {a b h u : ℝ} {q : B → ℝ} {z : Z → B → ℝ} {F G : Finset B}

abbrev Key := ℕ ×ₗ ℕ

def key (N : ℕ) (b u : ℝ) (q : B → ℝ) (z : Z → B → ℝ)
    (F G : Finset B) (i : B) : Key :=
  toLex (category F G i, tally N b u q z i)

theorem key_eq {i j : B} :
    key N b u q z F G i = key N b u q z F G j ↔ sameKey N b u q z F G i j := by
  rw [key,key,toLex.injective.eq_iff,Prod.mk.injEq,sameKey]

theorem key_lt {i j : B} :
    key N b u q z F G i < key N b u q z F G j ↔ invertedPair N b u q z F G i j :=
  Prod.Lex.toLex_lt_toLex

def keys (N : ℕ) (b u : ℝ) (q : B → ℝ) (z : Z → B → ℝ)
    (F G : Finset B) : List Key :=
  (univ.image (key N b u q z F G)).sort (· ≥ ·)

theorem keys_mem (i : B) : key N b u q z F G i ∈ keys N b u q z F G :=
  (mem_sort _).mpr (mem_image_of_mem _ (mem_univ _))

theorem keys_ordered :
    (keys N b u q z F G).Pairwise (· > ·) :=
  (sortedGT_sort _).pairwise

theorem Tracks.key_bound [Nonempty Z] (t : Tracks N a b u q z) (F G : Finset B)
    (hh : u ≤ h) (hq : ∀ i j, q i - q j ≤ 2*h) :
    ((keys N b u q z F G).length : ℝ) ≤ 28 * mult Z * (h/u) := by
  let U := univ.image (tally N b u q z)
  have hs : univ.image (key N b u q z F G) ⊆ (range 4 ×ˢ U).image toLex := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem toLex (mem_product.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (category_bound F G i)), mem_image_of_mem _ hi⟩)
  have hc := (card_le_card hs).trans card_image_le
  rw [card_product, card_range] at hc
  rw [keys, length_sort]
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  unfold U
  linarith only [t.group_count hh hq]

end
end SFM.BaseField.Slots

namespace SFM.BaseField.Runs

variable {ι κ : Type*} [LinearOrder κ]

def group (key : ι → κ) (k : κ) (u : List ι) := u.filter fun i => decide (key i = k)

def order (key : ι → κ) (ks : List κ) (u : List ι) :=
  ks.flatMap (fun k => group key k u)

@[simp] theorem mem_group {key : ι → κ} {k : κ} {u : List ι} {i : ι} :
    i ∈ group key k u ↔ i ∈ u ∧ key i = k := by simp [group]

@[simp] theorem mem_order {key : ι → κ} {ks : List κ} {u : List ι} {i : ι} :
    i ∈ order key ks u ↔ i ∈ u ∧ key i ∈ ks := by
  simp only [order,List.mem_flatMap,mem_group]
  constructor
  · rintro ⟨k,hk,hi,rfl⟩
    exact ⟨hi,hk⟩
  · exact fun hi => ⟨_,hi.2,hi.1,rfl⟩

theorem order_cons (key : ι → κ) (k : κ) (ks : List κ) (u : List ι) :
    order key (k::ks) u = group key k u ++ order key ks u := by simp [order]

theorem group_append (key : ι → κ) (k : κ) (u v : List ι) :
    group key k (u ++ v) = group key k u ++ group key k v := List.filter_append _ _

theorem order_perm (key : ι → κ) {ks : List κ} (h : ks.Nodup)
    (u : List ι) (hm : ∀ i ∈ u, key i ∈ ks) : (order key ks u).Perm u := by
  induction ks generalizing u with
  | nil =>
    cases u with
    | nil => exact .refl _
    | cons i u => exact (List.not_mem_nil (hm i List.mem_cons_self)).elim
  | cons k ks ih =>
    obtain ⟨hk,hd⟩ := List.nodup_cons.mp h
    let p := fun i => decide (key i = k)
    let v := u.filter (fun i => !p i)
    have hc (i : ι) (hi : i ∈ v) : key i ∈ ks := by
      obtain ⟨ha,hb⟩ := List.mem_filter.mp hi
      exact (List.mem_cons.mp (hm i ha)).resolve_left (by simpa [p] using hb)
    have he : order key ks v = order key ks u := by
      unfold order
      refine List.flatMap_congr fun a ha => ?_
      unfold group v p
      rw [List.filter_filter]
      refine List.filter_congr fun i _ => ?_
      by_cases hi : key i = a
      · have hn : a ≠ k := fun h' => hk (h' ▸ ha)
        simp [hi,hn]
      · simp [hi]
    have ht := ih hd v hc
    rw [he] at ht
    rw [order_cons]
    exact (ht.append_left _).trans (List.filter_append_perm p u)

theorem all_pairs {p : ι → ι → Prop} {u : List ι}
    (h : ∀ i ∈ u, ∀ j ∈ u, p i j) : u.Pairwise p := by
  induction u with
  | nil => exact .nil
  | cons i u ih =>
    exact .cons (fun j hj => h _ List.mem_cons_self _ (List.mem_cons_of_mem _ hj))
      (ih (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)))

theorem order_sorted (key : ι → κ) {ks : List κ} (hs : ks.Pairwise (· > ·))
    (u : List ι) : (order key ks u).Pairwise (fun i j => key j ≤ key i) := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih =>
    obtain ⟨hk,hs'⟩ := List.pairwise_cons.mp hs
    rw [order_cons,List.pairwise_append]
    refine ⟨?_,ih hs',?_⟩
    · exact all_pairs fun i hi j hj =>
        ((mem_group.mp hj).2.trans (mem_group.mp hi).2.symm).le
    · exact fun i hi j hj => (hk _ (mem_order.mp hj).2).le.trans_eq (mem_group.mp hi).2.symm

end SFM.BaseField.Runs
