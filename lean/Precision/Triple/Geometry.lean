module

public import Precision.Triple.Certificates

/-!
The witnesses are simple, connected and linear, and their maximum
vertex degree is at most three. Connectivity means any two vertices
are linked by a chain of hyperedges.
-/

@[expose] public section
namespace Precision.Triple
open Finset

variable {h i j v w : ℕ}

theorem shared_vertex (hh : 6 ≤ h) (hi : i < h+8) (hj : j < h+8) (hne : i ≠ j)
    (hvi : v ∈ raw h i) (hvj : v ∈ raw h j)
    (hwi : w ∈ raw h i) (hwj : w ∈ raw h j) : v = w := by
  obtain ⟨a,b,c,ei,s⟩ := raw_shape hi
  obtain ⟨d,e,f,ej,t⟩ := raw_shape hj
  simp only [ei, ej, mem_insert, mem_singleton] at hvi hvj hwi hwj
  unfold Shape at s t
  omega

theorem linear (hh : 6 ≤ h) (i j : Fin (h+8)) (hne : i ≠ j) :
    (edge h i ∩ edge h j).card ≤ 1 := by
  apply card_le_one.mpr
  intro v hv w hw
  simp only [mem_inter, mem_edge] at hv hw
  exact Fin.ext (shared_vertex hh i.isLt j.isLt (mt Fin.ext hne) hv.1 hv.2 hw.1 hw.2)

theorem degree_bound (hh : 6 ≤ h) (v : Fin (h+13)) :
    (univ.filter fun i => v ∈ edge h i).card ≤ 3 := by
  rcases lt_or_ge v.val (h+8) with hv | hv
  · rw [← raw_card hh hv]
    apply card_le_card_of_injOn Fin.val _ (fun _ _ _ _ e => Fin.val_injective e)
    intro i hi
    exact (core_symm hh i.isLt hv).mp (mem_edge.mp (mem_filter.mp hi).2)
  · obtain ⟨k, hk, eq⟩ : ∃ k < 5, v.val = h+8+k := ⟨v.val-(h+8), by omega, by omega⟩
    apply le_trans _ (show 1 ≤ 3 by decide)
    apply card_le_one.mpr
    intro i hi j hj
    have eqi (u : Fin (h+8)) (hu : v ∈ edge h u) : u.val = privateEdge h k := by
      rwa [mem_edge, eq, mem_private hh u.isLt hk] at hu
    exact Fin.ext ((eqi i (mem_filter.mp hi).2).trans (eqi j (mem_filter.mp hj).2).symm)

/-- Every edge except the first meets an earlier edge. -/
theorem raw_previous (hh : 6 ≤ h) (hi : i < h+8) (hp : 0 < i) :
    ∃ j < i, ∃ v, v ∈ raw h i ∧ v ∈ raw h j := by
  let j := if i = 4 then 0 else i-1
  let v := if i ≤ 2 then h+4 else if i = 3 then h+7 else if i = 4 then h+3
    else if i ≤ h+3 then h+8-i else if i ≤ h+5 then 0 else 3
  have hj : j < i := by unfold j; split_ifs <;> omega
  refine ⟨j, hj, v, ?_⟩
  obtain ⟨a,b,c,ei,s⟩ := raw_shape hi
  obtain ⟨d,e,f,ej,t⟩ := raw_shape (hj.trans hi)
  simp only [ei, ej, mem_insert, mem_singleton]
  unfold Shape at s t
  have jp : (i = 4 ∧ j = 0) ∨ (i ≠ 4 ∧ j+1 = i) := by
    unfold j
    split_ifs <;> omega
  unfold v
  split_ifs <;> omega

def Connected {E V : Type*} (e : E → Finset V) : Prop :=
  ∀ p q, Relation.EqvGen (fun a b => ∃ i, a ∈ e i ∧ b ∈ e i) p q

theorem incident (hh : 6 ≤ h) (v : Fin (h+13)) : ∃ i, v ∈ edge h i := by
  by_contra! hn
  have hz : mass h v.val = 0 := by
    rw [← load_eq_mass]
    simp [load, hn]
  rcases lt_or_ge v.val (h+8) with hv | hv
  · rw [core_mass hh hv] at hz
    exact one_ne_zero hz
  · obtain ⟨k, hk, eq⟩ : ∃ k < 5, v.val = h+8+k := ⟨v.val-(h+8), by omega, by omega⟩
    rw [eq, private_mass hh hk] at hz
    exact (wt_open hh (privateEdge_lt _ hk)).1.ne' hz

theorem connected (hh : 6 ≤ h) : Connected (edge h) := by
  let r := fun a b => ∃ i, a ∈ edge h i ∧ b ∈ edge h i
  let p : Fin (h+13) := ⟨h+3, by omega⟩
  have link (i : Fin (h+8)) (v : Fin (h+13)) (hv : v ∈ edge h i) :
      Relation.EqvGen r p v := by
    induction i using WellFounded.induction (measure (Fin.val (n := h+8))).wf generalizing v with
    | h i ih =>
      by_cases hi : i.val = 0
      · apply Relation.EqvGen.rel
        exact ⟨i, mem_edge.mpr (by simp [hi, p, raw, triple]), hv⟩
      · obtain ⟨j,hj,u,hui,huj⟩ := raw_previous hh i.isLt (by omega)
        let w : Fin (h+13) := ⟨u, raw_range hh i.isLt hui⟩
        have prev := ih ⟨j,hj.trans i.isLt⟩ hj w (mem_edge.mpr huj)
        exact .trans _ _ _ prev (.rel _ _ ⟨i, mem_edge.mpr hui, hv⟩)
  intro v w
  obtain ⟨i, hi⟩ := incident hh v
  obtain ⟨j, hj⟩ := incident hh w
  exact .trans _ _ _ (.symm _ _ (link i v hi)) (link j w hj)

end Precision.Triple
