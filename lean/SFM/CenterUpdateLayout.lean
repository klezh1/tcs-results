module

public import SFM.CenterUpdateAtoms
public import SFM.SlabTilt

/-!
# Producing the reference layout

Sort atoms by decreasing rounded position, breaking ties by the public priority
of their physical delegate, as in the maintained greedy calculation. A full angular tie block
at a surviving midpoint consists exactly of the atoms of that slab.
The starting and finishing sets are therefore the original birth cuts,
even though the sort may be performed anew after each reset.
-/

@[expose] public section
namespace SFM.CenterUpdate.Current
open Finset Budget Interleave Slab Competitor
open scoped Classical
noncomputable section

variable {V Ω σ κ α ι : Type*} [Fintype V] [Fintype Ω] [Fintype κ] {s : Budget.Scale}
    {H : Current s V Ω σ κ}

theorem split_at_value (f : ι → ℝ) (t : ℝ) (l : List ι)
    (h : l.Pairwise (fun i j => f j ≤ f i)) :
    l = l.filter (fun i => decide (t < f i)) ++
      (l.filter (fun i => decide (f i = t)) ++ l.filter (fun i => decide (f i < t))) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hl,hs⟩ := List.pairwise_cons.mp h
    have hh := ih hs
    rcases lt_trichotomy t (f i) with ht | ht | ht
    · simpa only [List.filter_cons,decide_eq_true ht,decide_eq_false ht.ne',
        decide_eq_false (not_lt_of_ge ht.le),ite_true,Bool.false_eq_true,ite_false,List.cons_append]
        using congrArg (List.cons i) hh
    · have ha : l.filter (fun j => decide (t < f j)) = [] := by
        refine List.filter_eq_nil_iff.mpr ?_
        intro j hj
        simp [not_lt_of_ge ((hl j hj).trans_eq ht.symm)]
      rw [ha,List.nil_append] at hh
      subst t
      simp only [List.filter_cons,lt_self_iff_false,decide_false,Bool.false_eq_true,ite_false,
        ha,decide_true,ite_true,List.nil_append,List.cons_append]
      exact congrArg (List.cons i) hh
    · have ha : l.filter (fun j => decide (t < f j)) = [] := by
        refine List.filter_eq_nil_iff.mpr ?_
        intro j hj
        simp [not_lt_of_ge ((hl j hj).trans ht.le)]
      have hb : l.filter (fun j => decide (f j = t)) = [] := by
        refine List.filter_eq_nil_iff.mpr ?_
        intro j hj
        simp [((hl j hj).trans_lt ht).ne]
      rw [ha,hb,List.nil_append,List.nil_append] at hh
      simpa only [List.filter_cons,decide_eq_false (not_lt_of_ge ht.le),decide_eq_false ht.ne,
        decide_eq_true ht,Bool.false_eq_true,ite_false,ha,hb,ite_true,List.nil_append]
        using congrArg (List.cons i) hh

abbrev Survivor (H : Current s V Ω σ κ) := {z : σ // H.safe z}

namespace Active

variable [Fintype α] [DecidableEq α] (P : H.Active α)

def angular (i : P.Index) := H.q (P.mark i)

def orderKey (i : P.Index) : ℝᵒᵈ ×ₗ ℕ :=
  toLex (OrderDual.toDual (P.angular i), H.priority (P.mark i))

def order := (univ : Finset P.Index).toList.mergeSort (fun i j => decide (P.orderKey i ≤ P.orderKey j))

theorem order_perm : P.order.Perm univ.toList := List.mergeSort_perm _ _

theorem order_nodup : P.order.Nodup := P.order_perm.nodup_iff.mpr (nodup_toList _)

theorem all (i : P.Index) : i ∈ P.order := P.order_perm.mem_iff.mpr (mem_toList.mpr (mem_univ i))

theorem key_sorted : P.order.Pairwise (fun i j => P.orderKey i ≤ P.orderKey j) := by
  have h := List.pairwise_mergeSort
    (le := fun i j => decide (P.orderKey i ≤ P.orderKey j))
    (by intro i j k hi hj; exact decide_eq_true ((of_decide_eq_true hi).trans (of_decide_eq_true hj)))
    (by intro i j; simpa using le_total (P.orderKey i) (P.orderKey j)) univ.toList
  simpa only [order,decide_eq_true_eq] using h

theorem sorted : P.order.Pairwise (fun i j => P.angular j ≤ P.angular i) := by
  refine P.key_sorted.imp ?_
  intro i j h
  obtain h | ⟨h,_⟩ := Prod.Lex.toLex_le_toLex.mp h
  · exact le_of_lt (show P.angular j < P.angular i from h)
  · exact le_of_eq (show P.angular j = P.angular i from h.symm)

theorem order_length : P.order.length = Fintype.card P.Index := by
  rw [P.order_perm.length_eq,length_toList,card_univ]

def listAt (z : H.Survivor) := P.order.filter (fun i => decide (P.angular i = H.center z))

def before (z : H.Survivor) := P.order.filter (fun i => decide (H.center z < P.angular i))

theorem in_list {z : H.Survivor} {i : P.Index} :
    i ∈ P.listAt z ↔ H.tag (P.mark i) = some z.val := by
  simp [listAt,P.all,angular,(H.sides z.property (P.mark i)).2.2]

theorem here {z : H.Survivor} {x : α} :
    x ∈ cover P.members (P.listAt z) ↔ x ∈ P.region z := by
  rw [Slab.mem_cover_iff, P.mem_region]
  constructor
  · rintro ⟨i,hi,hx⟩
    exact (P.member_tag hx).trans (P.in_list.mp hi)
  · intro hx
    have hm : x ∈ P.members (P.atom x) := P.mem_atom.mpr rfl
    exact ⟨_,P.in_list.mpr ((P.member_tag hm).symm.trans hx),hm⟩

theorem preceding_here {z : H.Survivor} {x : α} :
    x ∈ cover P.members (P.before z) ↔ H.center z < H.q (P.vertex x) := by
  rw [Slab.mem_cover_iff]
  constructor
  · rintro ⟨i,hi,hx⟩
    rw [P.member_angle hx]
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  · intro hx
    have hm : x ∈ P.members (P.atom x) := P.mem_atom.mpr rfl
    rw [P.member_angle hm] at hx
    exact ⟨_,List.mem_filter.mpr ⟨P.all _,decide_eq_true hx⟩,hm⟩

theorem separate (z t : H.Survivor) (hne : z ≠ t) :
    Disjoint (cover P.members (P.listAt z)) (cover P.members (P.listAt t)) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have hz := P.mem_region.mp (P.here.mp hx)
  have ht := P.mem_region.mp (P.here.mp hy)
  exact hne (Subtype.ext (Option.some.inj (hz.symm.trans ht)))

def layout : Layout α P.Index H.Survivor where
  A := P.members
  order := P.order
  nodup := P.order_nodup
  all := by ext i; simp [P.all]
  disjoint := P.order_nodup.imp (fun h => P.members_disjoint _ _ h)
  full := by
    refine eq_univ_of_forall fun x => (Slab.mem_cover_iff _ _ _).mpr ?_
    exact ⟨P.atom x,P.all _,P.mem_atom.mpr rfl⟩
  leader := P.leader
  inside := P.inside
  rep x := P.leader (P.atom x)
  same _ _ hx := congrArg P.leader (P.mem_atom.mp hx)
  q := P.angular
  lo _ := (H.q_range _).1
  hi _ := (H.q_range _).2
  sorted := P.sorted
  atoms := P.listAt
  start z := cover P.members (P.before z)
  interval z := ⟨P.before z,_,split_at_value P.angular (H.center z) _ P.sorted,rfl⟩
  separate := P.separate
  outside i x hx ho := by
    cases ht : H.tag (P.mark i) with
    | none =>
      have hn := P.marked_none ht
      rw [hn] at hx ⊢
      rw [mem_singleton.mp hx]
    | some z =>
      let y : H.Survivor := ⟨z,(H.tag_eq.mp ht).2⟩
      exact (ho y (P.here.mpr (P.mem_region.mpr ((P.member_tag hx).trans ht)))).elim
  depth := Nat.clog 2 (Fintype.card P.Index)
  length z := by
    have hh : (P.listAt z).length ≤ P.order.length := List.length_filter_le _ _
    exact hh.trans (P.order_length.le.trans (Nat.le_pow_clog (by decide) _))

theorem owner (x : α) : SlabSlack.owner P.layout x = P.atom x :=
  SlabSlack.owner_eq (P.mem_atom.mpr rfl)

theorem layout_region (z : H.Survivor) : P.layout.region z = P.region z := by
  ext x
  exact P.here

theorem layout_start (z : H.Survivor) (x : α) :
    x ∈ P.layout.start z ↔ H.intervals.hi z < H.birth.p (P.vertex x) :=
  P.preceding_here.trans (H.sides z.property (P.vertex x)).1

theorem start_iff (z : H.Survivor) (i : P.Index) :
    i ∈ preceding P.layout z ↔ H.center z < H.q (P.mark i) := by
  have hi : P.leader i ∈ P.members i := P.inside i
  have he : P.layout.start z = cover P.members (P.layout.interval z).choose :=
    (P.layout.interval z).choose_spec.choose_spec.2
  change _ ↔ H.center z < H.q (P.vertex (P.leader i))
  rw [← P.preceding_here (z := z)]
  change _ ↔ P.leader i ∈ P.layout.start z
  rw [he,Slab.mem_cover_iff,preceding,List.mem_toFinset]
  constructor
  · intro h
    exact ⟨i,h,hi⟩
  · rintro ⟨j,hj,h⟩
    have hm := (P.mem_atom.mp h).symm.trans (P.mem_atom.mp hi)
    exact hm ▸ hj

theorem stop_iff (z : H.Survivor) (i : P.Index) :
    i ∈ including P.layout z ↔ H.center z ≤ H.q (P.mark i) := by
  rw [including,mem_union,P.start_iff,List.mem_toFinset]
  change _ ∨ i ∈ P.listAt z ↔ _
  rw [P.in_list,← (H.sides z.property (P.mark i)).2.2]
  exact ⟨fun h => h.elim le_of_lt (fun he => he.ge),fun h => h.lt_or_eq.imp_right Eq.symm⟩

theorem in_slab (z : H.Survivor) (i : P.Index) :
    (i ∈ including P.layout z ∧ i ∉ preceding P.layout z) ↔ H.tag (P.mark i) = some z.val := by
  rw [← mem_sdiff,slab_indices,List.mem_toFinset]
  exact P.in_list

variable [Fintype σ]

theorem treated (x : α) : x ∈ P.layout.treated ↔ H.treated (P.vertex x) := by
  simp only [Layout.treated,mem_biUnion,mem_univ,true_and,P.layout_region,P.mem_region]
  constructor
  · rintro ⟨z,hz⟩
    exact Option.ne_none_iff_exists'.mpr ⟨_,hz⟩
  · intro hx
    obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hx
    exact ⟨⟨z,(H.tag_eq.mp hz).2⟩,hz⟩

end Active
end
end SFM.CenterUpdate.Current
