module

public import SFM.FilterUnpaid
import Mathlib.Data.List.FinRange

/-!
# Persistent ordinals for registration occurrences

A repeated edge is a new slot, even if it is in the same inside batch.
For the matching, by contrast, each pair has at most one activation in
a batch and the pair and time are already a unique key.
-/

@[expose] public section
namespace SFM.FilterSweep
open Finset Movement Resample Information Ticks Budget InformationCost FilterEpoch
open scoped Classical
noncomputable section

variable {L Ω T J : Type*} [Fintype L] [Fintype Ω] {n N : ℕ} {H : History Ω T}
  {X : L → Ω → Bool} {lost : Ω → Prop}

def through (batch : Fin N → List J) : ℕ → List J
  | 0 => []
  | t+1 => if ht : t < N then batch ⟨t,ht⟩ ++ through batch t else through batch t

theorem through_mem (batch : Fin N → List J) (stamp : J → Fin N)
    (hs : ∀ t i, i ∈ batch t → stamp i = t) (i : J) (t : ℕ) :
    i ∈ through batch t ↔ (stamp i).val < t ∧ i ∈ batch (stamp i) := by
  induction t with
  | zero => simp [through]
  | succ t ih =>
    rw [through]
    split
    · next ht =>
      rw [List.mem_append, ih]
      constructor
      · rintro (hi | ⟨hi, hi'⟩)
        · rw [hs _ i hi]
          exact ⟨Nat.lt_succ_self _, hi⟩
        · exact ⟨Nat.lt_succ_of_lt hi, hi'⟩
      · rintro ⟨hi, hi'⟩
        rcases (Nat.le_of_lt_succ hi).eq_or_lt with he | he
        · left
          rwa [show (⟨t,ht⟩ : Fin N) = stamp i from Fin.ext he.symm]
        · exact .inr ⟨he, hi'⟩
    · next ht =>
      have := (stamp i).isLt
      rw [ih, and_iff_right (show (stamp i).val < t by omega),
        and_iff_right (show (stamp i).val < t+1 by omega)]

theorem through_nodup (batch : Fin N → List J) (stamp : J → Fin N)
    (hs : ∀ t i, i ∈ batch t → stamp i = t) (hn : ∀ t, (batch t).Nodup) (t : ℕ) :
    (through batch t).Nodup := by
  induction t with
  | zero => exact .nil
  | succ t ih =>
    rw [through]
    split
    · apply List.nodup_append.mpr
      refine ⟨hn _, ih, ?_⟩
      intro i hi j hj h
      subst j
      have ht := ((through_mem batch stamp hs i t).mp hj).1
      rw [hs _ i hi] at ht
      exact lt_irrefl _ ht
    · exact ih

namespace Timeline
variable (D : Timeline H X n) (l : Levels n)

abbrev InnerKey (L : Type*) [Fintype L] (N : ℕ) :=
  Fin N × Fin (capacity L) × (L × L)
abbrev InnerId (L : Type*) [Fintype L] (N : ℕ) := Fin (Fintype.card (InnerKey L N))
def index (i : InnerId L N) : InnerKey L N := (Fintype.equivFin _).symm i

theorem inner_length (a : Ω) (t : ℕ) : (D.inside l t a).length ≤ capacity L := by
  have hh := Crossing.insertion_bound (((D.frame (t+1) a).data l).history.mono (subset_univ _))
  rw [D.inside_next, List.length_append, card_univ] at hh
  exact (Nat.le_add_right _ _).trans hh

def codeBatch (t : Fin N) (G : {M : List (L × L) // M.length ≤ capacity L}) :
    List (InnerId L N) :=
  List.ofFn (fun j : Fin G.val.length => Fintype.equivFin (InnerKey L N)
    (t, ⟨j.val, j.isLt.trans_le G.property⟩, G.val.get j))

def innerBatch (a : Ω) (t : Fin N) : List (InnerId L N) :=
  codeBatch t ⟨D.inside l t.val a, D.inner_length l a _⟩

def outerBatch (a : Ω) (t : Fin N) : List (CrossId L N) :=
  (D.outside l t.val a).map fun e => Fintype.equivFin (CrossKey L N) (t, e)

theorem inner_time (a : Ω) (t : Fin N) (i : InnerId L N) (hi : i ∈ D.innerBatch l a t) :
    (index i).1 = t := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
  rw [index, Equiv.symm_apply_apply]

theorem outer_time (a : Ω) (t : Fin N) (i : CrossId L N) (hi : i ∈ D.outerBatch l a t) :
    (key i).1 = t := by
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hi
  rw [key, Equiv.symm_apply_apply]

theorem inner_nodup (a : Ω) (t : Fin N) : (D.innerBatch l a t).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j h
  have he := (Fintype.equivFin (InnerKey L N)).injective h
  exact Fin.ext (congrArg (fun x : Fin (capacity L) => x.val) (Prod.mk.inj (Prod.mk.inj he).2).1)

theorem outer_nodup (a : Ω) (t : Fin N) : (D.outerBatch l a t).Nodup := by
  refine List.Nodup.map ?_ (List.nodup_append.mp (distinct (D.outer_matching l t.val a))).1
  intro i j h
  exact (Prod.mk.inj ((Fintype.equivFin (CrossKey L N)).injective h)).2

theorem inner_map (a : Ω) (t : Fin N) :
    (D.innerBatch l a t).map (fun i => (index i).2.2) = D.inside l t.val a := by
  rw [innerBatch, codeBatch, List.map_ofFn]
  simpa only [Function.comp_def, index, Equiv.symm_apply_apply] using List.ofFn_get (D.inside l t.val a)

theorem outer_map (a : Ω) (t : Fin N) :
    (D.outerBatch l a t).map (fun i => (key i).2) = D.outside l t.val a := by
  simp [outerBatch, List.map_map, Function.comp_def, key]

theorem inner_eq (t : Fin N) {a b : Ω} (he : H.info t.val a = H.info t.val b) :
    D.innerBatch l a t = D.innerBatch l b t := by
  exact congrArg (codeBatch t) (Subtype.ext (D.inside_eq l he))

theorem outer_mem (a : Ω) (i : CrossId L N) :
    i ∈ D.outerBatch l a (key i).1 ↔ (D.additions l N).active i a := by
  rw [outerBatch, List.mem_map]
  constructor
  · rintro ⟨e, he, hh⟩
    have h : e = (key i).2 := congrArg Prod.snd
      ((Fintype.equivFin (CrossKey L N)).eq_symm_apply.mpr hh)
    rw [h] at he
    exact he
  · intro h
    exact ⟨(key i).2, h, (Fintype.equivFin (CrossKey L N)).apply_symm_apply _⟩

def inserts (N : ℕ) : Epoch.Selections Ω (InnerId L N) (ℕ × T) where
  view i := (launch H (index i).1).view
  active i a := i ∈ D.innerBatch l a (index i).1
  publicChoice i a b he := by rw [D.inner_eq l (index i).1 (Prod.mk.inj he).2]

theorem inner_short (i : InnerId L N) (a : Ω) (hi : (D.inserts l N).active i a) :
    D.awake (index i).1.val a ∧ D.weight (index i).1.val a (index i).2.2.1 (index i).2.2.2
      ≤ 5 * unit l := by
  apply D.inside_short
  rw [← D.inner_map l a (index i).1]
  exact List.mem_map.mpr ⟨i, hi, rfl⟩

end Timeline
end
end SFM.FilterSweep
