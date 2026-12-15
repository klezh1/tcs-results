module

public import SFM.CenterUpdateSlicePort

/-!
# Exact local order including ties
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g') {a b : ℝ}

instance (a b q : ℝ) : Decidable (within a b q) := by
  unfold within
  infer_instance

def picked (a b : ℝ) :=
  J.active.order.filter fun i => decide (within a b (J.active.angular i))

def sliceList (a b : ℝ) : List (Segment J a b) :=
  (picked J a b).attach.map fun i =>
    ⟨i.val,by
      have hi := i.property
      unfold picked at hi
      exact of_decide_eq_true (List.mem_filter.mp hi).2⟩

theorem sliceList_map (a b : ℝ) :
    (sliceList J a b).map (inclusion J a b) = picked J a b := by
  rw [sliceList,List.map_map]
  exact List.attach_map_subtype_val _

theorem sliceList_nodup (a b : ℝ) : (sliceList J a b).Nodup := by
  apply List.Nodup.of_map (inclusion J a b)
  rw [sliceList_map]
  exact J.active.order_nodup.filter _

theorem sliceList_all (i : Segment J a b) : i ∈ sliceList J a b := by
  have hi : inclusion J a b i ∈ picked J a b :=
    List.mem_filter.mpr ⟨J.active.all _,decide_eq_true i.property⟩
  rw [← sliceList_map,List.mem_map] at hi
  obtain ⟨j,hj,he⟩ := hi
  rwa [← (inclusion J a b).injective he]

theorem sliceList_sorted (a b : ℝ) :
    (sliceList J a b).Pairwise fun i j => J.active.orderKey i.val ≤ J.active.orderKey j.val := by
  have hh : (picked J a b).Pairwise fun i j => J.active.orderKey i ≤ J.active.orderKey j :=
    J.active.key_sorted.filter _
  rw [← sliceList_map,List.pairwise_map] at hh
  exact hh

theorem orderKey_inj : Function.Injective J.active.orderKey := by
  intro i j he
  apply J.delegate.injective
  apply J.naming.embedding.injective
  exact congrArg (fun x : ℝᵒᵈ ×ₗ ℕ => (ofLex x).2) he

namespace Clean
variable {J J'} (C : Clean J J' a b)

theorem key_eq (i : Segment J a b) :
    J.active.orderKey i = J'.active.orderKey (C.localEquiv i) := by
  change toLex (OrderDual.toDual (J.active.layout.q i), E.order (J.active.mark i)) =
    toLex (OrderDual.toDual (J'.active.layout.q (C.localEquiv i)),
      E.order (J'.active.mark (C.localEquiv i)))
  rw [C.q_eq,C.mark_eq]

theorem list_eq :
    (sliceList J a b).map C.localEquiv = sliceList J' a b := by
  have hp : ((sliceList J a b).map C.localEquiv).Perm (sliceList J' a b) := by
    apply (List.perm_ext_iff_of_nodup
      ((sliceList_nodup J a b).map C.localEquiv.injective) (sliceList_nodup J' a b)).mpr
    intro i
    exact iff_of_true (List.mem_map.mpr ⟨_,sliceList_all J (C.localEquiv.symm i),
      C.localEquiv.apply_symm_apply i⟩) (sliceList_all J' i)
  refine hp.eq_of_pairwise (le := fun i j : Segment J' a b => J'.active.orderKey i.val ≤ J'.active.orderKey j.val)
    (fun _ _ _ _ h h' => Subtype.ext (orderKey_inj J' (le_antisymm h h')))
    ?_ (sliceList_sorted J' a b)
  rw [List.pairwise_map]
  refine (sliceList_sorted J a b).imp ?_
  intro i j h
  rw [← C.key_eq,← C.key_eq]
  exact h

end Clean
end
end SFM.LiveProgress.Reset.Projection
