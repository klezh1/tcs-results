module

public import SFM.BaseFieldScene
public import SFM.BaseFieldRunPrice
public import SFM.SlabReference

/-!
# Addresses for scanning the priority order

Every distinct key present in the segment adds one prefix. Empty key
groups need no address. In particular changing the numerical values of
the keys while preserving their weak order leaves the addresses unchanged.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave Runs Slots
open scoped Classical
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    (R : Scene α ι B Z) (P : Finset α) (l : List ι)

def threshold (k : Key) := P ∪ cover R.atom (l.filter fun i => decide (k ≤ R.key i))

def cuts := insert P ((l.map R.key).toFinset.image (R.threshold P l))

theorem start_cut : P ∈ R.cuts P l := mem_insert_self _ _

theorem mem_cut (k : Key) (x : α) :
    x ∈ R.threshold P l k ↔ x ∈ P ∨ ∃ i ∈ l, k ≤ R.key i ∧ x ∈ R.atom i := by
  simp only [threshold,mem_union,Slab.mem_cover_iff,List.mem_filter,decide_eq_true_eq]
  aesop

theorem mem_cuts (X : Finset α) :
    X ∈ R.cuts P l ↔ X = P ∨ ∃ i ∈ l, R.threshold P l (R.key i) = X := by
  simp only [cuts,mem_insert,mem_image,List.mem_toFinset,List.mem_map]
  aesop

theorem cuts_card : (R.cuts P l).card ≤ R.keys.length+1 := by
  have hk : (l.map R.key).toFinset ⊆ R.keys.toFinset := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    exact List.mem_toFinset.mpr (keys_mem (R.label i))
  exact (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans
      ((card_le_card hk).trans (List.toFinset_card_le _))) _)

variable {B' Z' : Type} [Fintype B'] [DecidableEq B'] [Fintype Z']
    (S : Scene α ι B' Z')

theorem threshold_eq (ha : ∀ i ∈ l, R.atom i = S.atom i)
    (hk : ∀ i ∈ l, ∀ j ∈ l, R.key i ≤ R.key j ↔ S.key i ≤ S.key j)
    (i : ι) (hi : i ∈ l) :
    R.threshold P l (R.key i) = S.threshold P l (S.key i) := by
  ext x
  rw [mem_cut,mem_cut]
  refine or_congr_right <| exists_congr fun j => and_congr_right fun hj => ?_
  rw [hk i hi j hj,ha j hj]

theorem cuts_eq (ha : ∀ i ∈ l, R.atom i = S.atom i)
    (hk : ∀ i ∈ l, ∀ j ∈ l, R.key i ≤ R.key j ↔ S.key i ≤ S.key j) :
    R.cuts P l = S.cuts P l := by
  ext X
  rw [mem_cuts,mem_cuts]
  refine or_congr_right <| exists_congr fun i => and_congr_right fun hi => ?_
  rw [R.threshold_eq P l S ha hk i hi]

end
end SFM.BaseField.Scene
