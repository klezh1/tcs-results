module

public import SFM.BaseFieldKeys

/-!
# Locality of stable sorting

Changing key names, or adding keys used only outside a segment, has
no effect on the segment if all comparisons inside it stay the same.
-/

@[expose] public section
namespace SFM.BaseField.Runs

variable {ι κ κ' : Type*} [LinearOrder κ] [LinearOrder κ']
    {key : ι → κ} {key' : ι → κ'} {ks : List κ} {ks' : List κ'} {l : List ι}

theorem no_group {k : κ} (h : ∀ i ∈ l, key i ≠ k) : group key k l = [] := by
  by_contra hn
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hn
  exact h i (mem_group.mp hi).1 (mem_group.mp hi).2

theorem order_head {i : ι} (ho : ∀ j ∈ l, key j ≤ key i)
    (hk : ks.Pairwise (· > ·)) (hi : key i ∈ ks) :
    order key ks (i::l) = i :: order key ks l := by
  induction ks with
  | nil => cases hi
  | cons k ks ih =>
    obtain ⟨hu,hk⟩ := List.pairwise_cons.mp hk
    rw [order_cons,order_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · have ht : order key ks (i::l) = order key ks l := by
        apply List.flatMap_congr
        intro t h
        have hn := ne_of_gt (hu _ h)
        simp [group,hn]
      rw [ht]
      simp [group]
    · have hlt : key i < k := hu _ hi
      have he : group key k l = [] :=
        no_group (fun j hj => ne_of_lt ((ho _ hj).trans_lt hlt))
      have he' : group key k (i::l) = [] := by
        rw [group,List.filter_cons_of_neg (by simp [hlt.ne])]
        exact he
      rw [he,he',List.nil_append,List.nil_append,ih hk hi]

theorem order_self (hk : ks.Pairwise (· > ·)) (hm : ∀ i ∈ l, key i ∈ ks)
    (ho : l.Pairwise fun i j => key j ≤ key i) : order key ks l = l := by
  induction l with
  | nil => exact (order_perm key (hk.imp (fun h => ne_of_gt h)) [] hm).symm.nil_eq.symm
  | cons i l ih =>
    obtain ⟨hi,ho⟩ := List.pairwise_cons.mp ho
    rw [order_head hi hk (hm _ List.mem_cons_self),ih
      (fun j hj => hm _ (List.mem_cons_of_mem _ hj)) ho]

theorem group_order {k : κ} (hk : ks.Nodup) (hm : k ∈ ks) :
    group key k (order key ks l) = group key k l := by
  induction ks with
  | nil => cases hm
  | cons j ks ih =>
    obtain ⟨hn,hk⟩ := List.nodup_cons.mp hk
    rw [order_cons,group_append]
    rcases List.mem_cons.mp hm with rfl | hm
    · have ht : group key k (order key ks l) = [] :=
        no_group fun i hi h => hn (h ▸ (mem_order.mp hi).2)
      rw [ht,List.append_nil]
      simp [group,List.filter_filter]
    · have ht : group key k (group key j l) = [] :=
        no_group fun i hi h => hn (((mem_group.mp hi).2.symm.trans h).symm ▸ hm)
      rw [ht,List.nil_append,ih hk hm]

theorem order_congr (hk : ks.Pairwise (· > ·)) (hk' : ks'.Pairwise (· > ·))
    (hm : ∀ i ∈ l, key i ∈ ks) (hm' : ∀ i ∈ l, key' i ∈ ks')
    (h : ∀ i ∈ l, ∀ j ∈ l, key i < key j ↔ key' i < key' j) :
    order key ks l = order key' ks' l := by
  let v := order key' ks' l
  have hv : ∀ i ∈ v, i ∈ l := fun i hi => (mem_order.mp hi).1
  have hs : v.Pairwise (fun i j => key j ≤ key i) := by
    apply (order_sorted key' hk' l).imp_of_mem
    intro i j hi hj he
    exact le_of_not_gt (fun g => (not_lt_of_ge he) ((h i (hv _ hi) j (hv _ hj)).mp g))
  refine Eq.trans ?_ (order_self hk (fun i hi => hm i (hv _ hi)) hs)
  apply List.flatMap_congr
  intro k _
  by_cases ha : ∃ i ∈ l, key i = k
  · obtain ⟨i,hi,rfl⟩ := ha
    have he {u : List ι} (hu : ∀ j ∈ u, j ∈ l) : group key (key i) u = group key' (key' i) u := by
      apply List.filter_congr
      intro j hj
      have heq : key j = key i ↔ key' j = key' i := by
        rw [le_antisymm_iff,le_antisymm_iff,← not_lt,← not_lt,← not_lt,← not_lt,
          h i hi j (hu _ hj),h j (hu _ hj) i hi]
      simp only [heq]
    rw [he (fun _ h => h),he hv]
    exact (group_order (hk'.imp (fun g => ne_of_gt g)) (hm' _ hi)).symm
  · push Not at ha
    rw [no_group ha,no_group (fun i hi => ha i (hv i hi))]

end SFM.BaseField.Runs
