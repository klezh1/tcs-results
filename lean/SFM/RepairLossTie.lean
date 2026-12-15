module

public import SFM.BaseFieldSortPrice
public import SFM.BaseFieldOrderLocal

/-!
# A locally sorted reference for the loss invoice

At a fixed angular value first refine the tie by the stable field key.
The original score is unchanged. The residual can only decrease, and
the global stable sort is unaffected because each individual key
retains its original order. Thus the second stage can be priced by
the priority scan with a small list of endpoints per tie.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport Slots Runs
noncomputable section
open scoped Classical

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {R : Scene α ι B Z} {P : Finset α} {l m : List ι} {f : Finset α → ℝ}

def clumps (R : Scene α ι B Z) (l : List ι) : List (List ι) :=
  if ho : R.Ordered l then (chunks (R.q ∘ R.label) ho).choose else [l]

theorem clumps_spec (ho : R.Ordered l) :
    (R.clumps l).flatten = l ∧ (R.clumps l).length = R.positions l ∧
    ∀ v ∈ R.clumps l, constant (R.q ∘ R.label) v := by
  rw [clumps,dite_eq_left ho]
  exact (chunks (R.q ∘ R.label) ho).choose_spec

def localSort (R : Scene α ι B Z) (r : List (List ι)) := (r.map R.sorted).flatten

theorem localSort_cons (R : Scene α ι B Z) (u : List ι) (r : List (List ι)) :
    R.localSort (u::r) = R.sorted u ++ R.localSort r := rfl

theorem localSort_perm (R : Scene α ι B Z) (r : List (List ι)) :
    r.flatten.Perm (R.localSort r) := by
  induction r with
  | nil => exact .nil
  | cons u r ih => exact (R.sorted_perm u).append ih

theorem sorted_localSort (R : Scene α ι B Z) (r : List (List ι)) :
    R.sorted (R.localSort r) = R.sorted r.flatten := by
  apply List.flatMap_congr
  intro k hk
  induction r with
  | nil => rfl
  | cons u r ih =>
    rw [localSort_cons,List.flatten_cons,group_append,group_append,ih]
    exact congrArg (· ++ group R.key k r.flatten) (group_order (sort_nodup _ _) hk)

theorem localSort_ordered {r : List (List ι)}
    (hc : ∀ u ∈ r, constant (R.q ∘ R.label) u) (ho : R.Ordered r.flatten) :
    R.Ordered (R.localSort r) := by
  induction r with
  | nil => exact .nil
  | cons u r ih =>
    obtain ⟨hu,hr,hcross⟩ := List.pairwise_append.mp ho
    have hc' := hc _ List.mem_cons_self
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hc'.1
    have ht : R.Tied u := ⟨_,fun i hi => hc'.2 i hi x hx⟩
    exact List.pairwise_append.mpr ⟨(ht.perm (R.sorted_perm u)).ordered,
      ih (fun v hv => hc v (List.mem_cons_of_mem _ hv)) hr,
      fun i hi j hj => hcross i ((R.sorted_perm u).mem_iff.mpr hi)
        j ((R.localSort_perm r).mem_iff.mpr hj)⟩

theorem localSort_drop [Nonempty Z] {r : List (List ι)}
    (hc : ∀ u ∈ r, constant (R.q ∘ R.label) u) (hs : R.Segment P r.flatten)
    (hf : IsSubmodular f) : R.Drop f P r.flatten (R.localSort r) := by
  induction r generalizing P with
  | nil => simp [localSort,Drop]
  | cons u r ih =>
    rw [List.flatten_cons] at hs ⊢
    have hc' := hc _ List.mem_cons_self
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hc'.1
    have ht : R.Tied u := ⟨_,fun i hi => hc'.2 i hi x hx⟩
    have hp := R.sorted_perm u
    have hd : R.Drop f P u (R.sorted u) := by
      rw [Drop,ht.ordered.equal (ht.perm hp).ordered hp,sub_self,abs_zero]
      exact mul_nonneg zero_le_two (sub_nonneg.mpr (hs.split.1.optimal hf))
    exact hd.append (ih (fun v hv => hc v (List.mem_cons_of_mem _ hv)) hs.split.2.1)
      hp (R.localSort_perm r)

end
end SFM.BaseField.Scene
