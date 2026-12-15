module

public import SFM.BaseFieldBlocks
public import SFM.BaseFieldShare

/-!
# Terminal comparisons indexed by pairs of runs

A panel installs one instruction on each pair of runs. Its prefix
contains precisely the preceding runs on both sides. Finite indices
retain this address when the interior of any run is permuted.
-/

@[expose] public section
noncomputable section
namespace SFM.BaseField
open Finset Interleave PriceTransport SFM.PriceTransport.Path

variable {α ι : Type} {X : Type*} [DecidableEq α] {n m : ℕ}

/-- Flatten a finite ordered family of runs. -/
def rows (L : Fin n → List ι) := (List.ofFn L).flatten

def earlier (L : Fin n → List ι) (i : Fin n) := ((List.ofFn L).take i.val).flatten

def later (L : Fin n → List ι) (i : Fin n) := ((List.ofFn L).drop (i.val+1)).flatten

def corner (A : ι → Finset α) (P : Finset α)
    (L : Fin n → List ι) (R : Fin m → List ι) (i : Fin n) (j : Fin m) :=
  P ∪ cover A (earlier L i) ∪ cover A (earlier R j)

structure Panel (A : ι → Finset α) (P : Finset α)
    (L : Fin n → List ι) (R : Fin m → List ι)
    (I : Fin n → Fin m → Instruction α ι) : Prop where
  pre : ∀ i j, (I i j).pre = corner A P L R i j
  source : ∀ i j, (I i j).old = L i ++ R j
  separate : ∀ i j, ∀ x ∈ L i, ∀ y ∈ R j, (I i j).tile x ≠ (I i j).tile y

namespace Panel

def entries (I : Fin n → Fin m → X) := (List.ofFn fun i ↦ List.ofFn (I i)).flatten

theorem mem_entries {I : Fin n → Fin m → X} {x : X} :
    x ∈ entries I ↔ ∃ i j, I i j = x := by
  simp only [entries,List.mem_flatten,List.mem_ofFn]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,h⟩
    exact ⟨i,List.mem_ofFn.mp h⟩
  · rintro ⟨i,j,rfl⟩
    exact ⟨_,⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩

theorem entries_length (I : Fin n → Fin m → X) :
    (entries I).length = n*m := by
  induction n with
  | zero => simp [entries]
  | succ n ih =>
    have ht := ih (fun i ↦ I i.succ)
    rw [entries,List.ofFn_succ,List.flatten_cons,List.length_append,List.length_ofFn]
    rw [entries] at ht
    rw [ht,Nat.succ_mul,Nat.add_comm]

theorem entries_map {Y : Type*} (I : Fin n → Fin m → X) (F : X → Y) :
    (entries I).map F = entries (fun i j ↦ F (I i j)) := by
  simp only [entries,List.map_flatten,List.map_ofFn,Function.comp_def]

theorem entries_sum (I : Fin n → Fin m → X) (F : X → ℝ) :
    ((entries I).map F).sum = ∑ i, ∑ j, F (I i j) := by
  have he (v : Fin m → X) : ((List.ofFn v).map F).sum = ∑ j, F (v j) := by
    clear I
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ,List.map_cons,List.sum_cons,Fin.sum_univ_succ]
      exact congrArg (_ + ·) (ih (fun j ↦ v j.succ))
  induction n with
  | zero => simp [entries]
  | succ n ih =>
    rw [entries,List.ofFn_succ,List.flatten_cons,List.map_append,List.sum_append,
      Fin.sum_univ_succ,he]
    exact congrArg (_ + ·) (ih (fun i ↦ I i.succ))

theorem rows_split (L : Fin n → List ι) (i : Fin n) :
    rows L = earlier L i ++ (L i ++ later L i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [rows,earlier,later,List.ofFn_succ]
    | succ i =>
      simpa only [rows,earlier,later,List.ofFn_succ,List.flatten_cons,Fin.val_succ,
        List.take_succ_cons,List.drop_succ_cons,List.append_assoc] using
        congrArg (L 0 ++ ·) (ih (fun j ↦ L j.succ) i)

theorem rows_perm {L L' : Fin n → List ι} (h : ∀ i, (L i).Perm (L' i)) :
    (rows L).Perm (rows L') := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    simp only [rows,List.ofFn_succ,List.flatten_cons]
    exact (h 0).append (ih (L := fun i ↦ L i.succ) (L' := fun i ↦ L' i.succ)
      (fun i ↦ h i.succ))

theorem earlier_perm {L L' : Fin n → List ι} (h : ∀ i, (L i).Perm (L' i)) (i : Fin n) :
    (earlier L i).Perm (earlier L' i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [earlier]
    | succ i =>
      simp only [earlier,List.ofFn_succ,List.flatten_cons,Fin.val_succ,List.take_succ_cons]
      exact (h 0).append (ih (L := fun i ↦ L i.succ) (L' := fun i ↦ L' i.succ)
        (fun i ↦ h i.succ) i)

theorem corner_eq (A : ι → Finset α) (P : Finset α)
    {L L' : Fin n → List ι} {R R' : Fin m → List ι}
    (hl : ∀ i, (L i).Perm (L' i)) (hr : ∀ j, (R j).Perm (R' j)) (i : Fin n) (j : Fin m) :
    corner A P L R i j = corner A P L' R' i j := by
  rw [corner,corner,Path.cover_perm A (earlier_perm hl i),Path.cover_perm A (earlier_perm hr j)]

theorem rectangles (A : ι → Finset α) (P : Finset α) (L : Fin n → List ι)
    (R : Fin m → List ι) (H : Finset α → List ι → List ι → ℝ) :
    grid (cover A) H P (List.ofFn L) (List.ofFn R) =
      ∑ i, ∑ j, H (corner A P L R i j) (L i) (R j) := by
  simp only [grid,PermutationClock.scan_slots,Clock.cover_tiles,corner,earlier]

variable [DecidableEq ι] {L : Fin n → List ι} {R : Fin m → List ι} {v : List ι}

omit [DecidableEq ι] in
theorem within_pair [DecidableEq X] (tile : ι → X) {l r : List ι}
    (hsep : ∀ x ∈ l, ∀ y ∈ r, tile x ≠ tile y) (p : ι → Bool)
    (hl : v.filter p = l) (hr : v.filter (fun x ↦ !p x) = r) :
    Within tile (l ++ r) v := by
  intro t
  rw [List.filter_append,← hl,← hr]
  let test := fun i ↦ tile i == t
  have hs (b : ι → Bool) : (v.filter b).filter test = (v.filter test).filter b := by
    rw [List.filter_filter,List.filter_filter]
    exact List.filter_congr fun i _ ↦ Bool.and_comm _ _
  rw [hs,hs]
  by_cases hp : ∀ i ∈ v.filter test, p i = true
  · have hz : (v.filter test).filter (fun x ↦ !p x) = [] :=
      List.filter_eq_nil_iff.mpr fun i hi ↦ by simp [hp i hi]
    rw [List.filter_eq_self.mpr hp,hz,List.append_nil]
  · push Not at hp
    obtain ⟨x,hx,hpx⟩ := hp
    obtain ⟨hx,hxt⟩ := List.mem_filter.mp hx
    have hxr : x ∈ r := by rw [← hr]; simp [hx,Bool.eq_false_iff.mpr hpx]
    have hm (i : ι) (hi : i ∈ v.filter test) : p i ≠ true := by
      obtain ⟨hi,hit⟩ := List.mem_filter.mp hi
      intro hpi
      exact hsep i (by rw [← hl]; simp [hi,hpi]) x hxr
        ((beq_iff_eq.mp hit).trans (beq_iff_eq.mp hxt).symm)
    rw [List.filter_eq_nil_iff.mpr hm,List.nil_append,List.filter_eq_self.mpr]
    exact fun i hi ↦ by simp [Bool.eq_false_iff.mpr (hm i hi)]

variable {A : ι → Finset α} {P : Finset α} {I : Fin n → Fin m → Instruction α ι}

/-- Re-use the installed panel even if both lists first rearrange
the interiors of their runs. Only the order of the runs is fixed. -/
theorem interleave (H : Panel A P L R I)
    {L' : Fin n → List ι} {R' : Fin m → List ι}
    (hL : ∀ i, (L i).Perm (L' i)) (hR : ∀ j, (R j).Perm (R' j)) (p : ι → Bool)
    (hv : v.Nodup) (hl : v.filter p = rows L') (hr : v.filter (fun x ↦ !p x) = rows R') :
    ∃ a, Ledger A P (rows L' ++ rows R') v a ∧
      a.map Instruction.anchor = (entries I).map Instruction.anchor := by
  have hw (i : Fin n) (j : Fin m) :
      Within (I i j).tile (L' i ++ R' j) (pairOrder v (L' i) (R' j)) := by
    have hsep (x : ι) (hx : x ∈ L' i) (y : ι) (hy : y ∈ R' j) :=
      H.separate i j x ((hL i).mem_iff.mpr hx) y ((hR j).mem_iff.mpr hy)
    have h := pairOrder_sides (ls := List.ofFn L') (rs := List.ofFn R') p hv hl hr
      (List.mem_ofFn.mpr ⟨i,rfl⟩) (List.mem_ofFn.mpr ⟨j,rfl⟩)
    exact within_pair _ hsep p h.1 h.2
  let J (i : Fin n) (j : Fin m) := (I i j).reorder _ _ (hw i j)
  refine ⟨entries J,⟨?_,?_,?_,?_⟩,?_⟩
  · rw [← hl,← hr]
    exact List.filter_append_perm p v
  · intro U hU
    obtain ⟨i,j,rfl⟩ := mem_entries.mp hU
    refine ⟨earlier L i ++ earlier R j,?_⟩
    change (I i j).pre = _
    rw [H.pre,corner,cover_append,union_assoc]
  · intro F
    have ht := stable_blocks (ls := List.ofFn L') (rs := List.ofFn R') A F P p hv hl hr
    rw [rectangles] at ht
    rw [entries_sum]
    refine Eq.trans ?_ ht.symm
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    simp only [J,Instruction.diff,Instruction.reorder,H.pre,corner_eq A P hL hR]
  · intro U hU x hx
    obtain ⟨i,j,rfl⟩ := mem_entries.mp hU
    change x ∈ L' i ++ R' j at hx
    rcases List.mem_append.mp hx with hx|hx
    · exact List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i,rfl⟩, hx⟩)
    exact List.mem_append_right _ (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨j,rfl⟩, hx⟩)
  · rw [entries_map,entries_map]
    congr 1
    funext i j
    have hp : (I i j).old.Perm (L' i ++ R' j) := by
      rw [H.source]
      exact (hL i).append (hR j)
    exact (I i j).anchor_reorder hp (hw i j)

omit [DecidableEq ι] in
theorem share {a b : List (Instruction α ι)}
    (h : a.map Instruction.anchor = b.map Instruction.anchor)
    (A : ι → Finset α) (f : Finset α → ℝ) (t : Instruction α ι → ℝ) :
    a.length = b.length ∧ bill A f a = bill A f b ∧
    measuredBill A f (stored t) a = measuredBill A f (stored t) b ∧
    a.flatMap (fun i ↦ i.reads A (stored t i)) =
      b.flatMap (fun i ↦ i.reads A (stored t i)) := by
  refine ⟨by simpa using congrArg List.length h,?_,?_,?_⟩
  · rw [← bill_anchor A f a,h,bill_anchor]
  · rw [← measuredBill_anchor,← measuredBill_anchor A f t b,h]
  · rw [← read_anchor,← read_anchor A t b,h]


end Panel
end SFM.BaseField
end

