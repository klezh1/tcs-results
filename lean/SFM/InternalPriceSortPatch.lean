module

public import SFM.InternalPriceSortedAt

/-!
# Refreshing only the nodes on the paths from changed labels

The local block is a consecutive sublist of the underlying order. We
count visits to the marked labels even if the same tied position
contains more than one mark. Unmarked subtrees need no comparisons.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport Slots Runs
open scoped Classical
noncomputable section

variable {α ι B Z Z' : Type} [DecidableEq α] [DecidableEq ι] [Fintype B] [DecidableEq B]
    [Fintype Z] [Fintype Z'] {R : Scene α ι B Z} {P : Finset α}
    (W : R.Witness Z') (χ : Finset ι)

def touches (χ : Finset ι) (l : List ι) := (l.filter fun i => decide (i ∈ χ)).length

theorem touches_append (l m : List ι) :
    touches χ (l ++ m) = touches χ l + touches χ m := by
  rw [touches,List.filter_append,List.length_append]
  rfl

theorem touches_none {l : List ι} (he : touches χ l = 0) : ∀ i ∈ l, i ∉ χ := by
  intro i hi hχ
  have h : i ∈ l.filter (fun i => decide (i ∈ χ)) := List.mem_filter.mpr ⟨hi,decide_eq_true hχ⟩
  rw [List.length_eq_zero_iff.mp he] at h
  exact List.not_mem_nil h

theorem touches_le {l : List ι} (hn : l.Nodup) : touches χ l ≤ χ.card := by
  rw [touches,← List.toFinset_card_of_nodup (hn.filter _)]
  exact card_le_card (fun _ hi => of_decide_eq_true (List.mem_filter.mp
    (List.mem_toFinset.mp hi)).2)

def patchAt (P : Finset α) : ℕ → List (List ι) → List (Instruction α ι)
  | 0, r => if touches χ r.flatten = 0 then [] else sortAt W P 0 r
  | d+1, r =>
    if touches χ r.flatten = 0 then [] else
    let u := r.take (2^d)
    let v := r.drop (2^d)
    patchAt P d u ++ patchAt (P ∪ cover R.atom u.flatten) d v ++
      R.mergeAt P u.flatten v.flatten

theorem patchAt_sublist (P : Finset α) (d : ℕ) (r : List (List ι)) :
    (patchAt W χ P d r).Sublist (sortAt W P d r) := by
  induction d generalizing P r with
  | zero =>
    rw [patchAt]
    split <;> simp
  | succ d ih =>
    by_cases hz : touches χ r.flatten = 0
    · simp [patchAt,hz]
    have he : r ≠ [] := by rintro rfl; exact hz rfl
    rw [patchAt,ite_eq_right hz,sortAt,ite_eq_right he]
    exact ((ih _ _).append (ih _ _)).append (List.Sublist.refl _)

variable [Nonempty Z] [Nonempty Z']

theorem patchAt_length (hs : R.Stock) (d : ℕ) (r : List (List ι))
    (h : R.Segment P r.flatten) (ho : R.Ordered r.flatten)
    (hc : ∀ u ∈ r, constant (R.q ∘ R.label) u)
    (hd : r.length ≤ 2^d) :
    (patchAt W χ P d r).length ≤ R.callsAt d (touches χ r.flatten) := by
  induction d generalizing P r with
  | zero =>
    rw [patchAt]
    split
    · exact Nat.zero_le _
    next hz =>
      have hl : r.length ≤ touches χ r.flatten :=
        (show r.length ≤ 1 by simpa using hd).trans (Nat.pos_of_ne_zero hz)
      exact (sortAt_valid W hs 0 r h ho hc hd).2.2.1.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl))
  | succ d ih =>
    by_cases hz : touches χ r.flatten = 0
    · rw [patchAt,ite_eq_left hz]
      exact Nat.zero_le _
    let u := r.take (2^d)
    let v := r.drop (2^d)
    have hr : u ++ v = r := List.take_append_drop _ _
    have hf : r.flatten = u.flatten ++ v.flatten := by rw [← List.flatten_append,hr]
    have ht : touches χ r.flatten = touches χ u.flatten + touches χ v.flatten := by
      rw [hf,touches_append]
    have hu : u.length ≤ 2^d := by simp [u]
    have hv : v.length ≤ 2^d := by
      rw [pow_succ] at hd
      unfold v
      rw [List.length_drop]
      omega
    rw [hf] at h ho
    have hl := ih u h.split.1 ho.split.1 (fun l hl =>
      hc l (hr ▸ List.mem_append_left v hl)) hu
    have hm := ih v h.split.2.1 ho.split.2.1 (fun l hl =>
      hc l (hr ▸ List.mem_append_right u hl)) hv
    rw [patchAt,ite_eq_right hz,ht,List.length_append,List.length_append]
    have hp : 0 < touches χ u.flatten + touches χ v.flatten := ht ▸ Nat.pos_of_ne_zero hz
    exact (Nat.add_le_add (Nat.add_le_add hl hm) (mergeAt_valid h ho).2.2.1).trans
      (R.callsAt_succ d _ _ hp)

end
end SFM.BaseField.Scene
