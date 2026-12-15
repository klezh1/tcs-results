module

public import SFM.RepairPort
public import SFM.BaseFieldParities

/-!
# Naming local pilot atoms by position

Every nonempty enlarged window is represented on the ordinal interval
whose size is its actual number of labels. Both sparse and primary
windows use this representation. Equal ordered windows therefore share
the same local label type and the same public source order.
-/

@[expose] public section
namespace SFM.Repair.Port
open Finset BaseField.Windows Widths
open scoped Classical
noncomputable section

variable {α V : Type} (A : α → Finset V)

def ofList (P : Finset V) (u : List α) (hu : u.Nodup) (he : u ≠ []) :
    Port (Fin u.length) V α := by
  haveI : Nonempty (Fin u.length) := ⟨⟨0,List.length_pos_iff.mpr he⟩⟩
  exact ⟨A,P,⟨u.get,List.nodup_iff_injective_get.mp hu⟩,Function.invFun u.get,
    Function.leftInverse_invFun (List.nodup_iff_injective_get.mp hu)⟩

theorem ofList_map (P : Finset V) (u : List α) (hu : u.Nodup) (he : u ≠ []) :
    (List.finRange u.length).map (ofList A P u hu he).e = u :=
  List.map_get_finRange u

def localList (R : ℝ) (j : ℤ) (q : α → ℝ) (L : List α) :=
  L.filter fun i => decide (inside R j (q i))

variable (R : ℝ) (j : ℤ) (q : α → ℝ) (L : List α)
  (hall : ∀ i, i ∈ L) (hnd : L.Nodup)

theorem local_mem (i : Fin (localList R j q L).length) :
    inside R j (q ((localList R j q L).get i)) :=
  of_decide_eq_true (List.mem_filter.mp ((localList R j q L).get_mem i)).2

def windowEquiv (hall : ∀ i, i ∈ L) (hnd : L.Nodup) :
    Fin (localList R j q L).length ≃ Region R j q :=
  Equiv.ofBijective
    (fun i => ⟨(localList R j q L).get i,local_mem R j q L i⟩)
    ⟨fun _ _ he =>
      List.nodup_iff_injective_get.mp (show (localList R j q L).Nodup from hnd.filter _)
        (congrArg Subtype.val he), by
      intro x
      have hx : x.val ∈ localList R j q L :=
        List.mem_filter.mpr ⟨hall _,decide_eq_true x.property⟩
      obtain ⟨k,hk⟩ := List.mem_iff_get.mp hx
      exact ⟨k,Subtype.ext hk⟩⟩

include hall in
theorem local_ne (x : Region R j q) : localList R j q L ≠ [] := by
  have hx : x.val ∈ localList R j q L :=
    List.mem_filter.mpr ⟨hall _,decide_eq_true x.property⟩
  exact List.ne_nil_of_mem hx

variable [Fintype α] [DecidableEq V]

def window (hall : ∀ i, i ∈ L) (hnd : L.Nodup) (x : Region R j q) :
    Port (Fin (localList R j q L).length) V α :=
  ofList A ((BaseField.Windows.preceding R j q).biUnion A) (localList R j q L) (hnd.filter _)
    (local_ne R j q L hall x)

variable (x : Region R j q)

theorem window_map :
    (List.finRange (localList R j q L).length).map (window A R j q L hall hnd x).e =
      localList R j q L := List.map_get_finRange _

theorem window_get (i : Fin (localList R j q L).length) :
    (window A R j q L hall hnd x).e i =
      (windowEquiv R j q L hall hnd i).val := rfl

theorem window_free (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (i : Fin (localList R j q L).length) :
    Disjoint (window A R j q L hall hnd x).pre (A ((window A R j q L hall hnd x).e i)) := by
  refine disjoint_left.mpr ?_
  intro v hv hv'
  obtain ⟨k,hk,hvk⟩ := mem_biUnion.mp hv
  have he : k ≠ (window A R j q L hall hnd x).e i := by
    intro h
    subst k
    exact (local_mem R j q L i).2.not_ge ((mem_upperSet _ _ _).mp hk)
  exact disjoint_left.mp (hd _ _ he) hvk hv'

end
end SFM.Repair.Port
