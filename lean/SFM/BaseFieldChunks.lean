module

public import SFM.BaseFieldKeys

/-!
# Splitting an ordered list into constant nonempty runs

The number of runs is exactly the number of occupied positions. The
argument applies to both the initial positions and the final sort keys.
-/

@[expose] public section
namespace SFM.BaseField.Runs
open Finset
noncomputable section

variable {ι K : Type} [LinearOrder K] (key : ι → K)

def occupied (key : ι → K) (l : List ι) : Finset K :=
  (l.map key).toFinset

@[simp] theorem mem_occupied {l : List ι} {k : K} :
    k ∈ occupied key l ↔ ∃ i ∈ l, key i = k := by
  simp only [occupied,List.mem_toFinset,List.mem_map]

theorem occupied_cons (i : ι) (l : List ι) :
    occupied key (i::l) = insert (key i) (occupied key l) := by
  simp [occupied]

def constant (key : ι → K) (l : List ι) : Prop :=
  l ≠ [] ∧ ∀ i ∈ l, ∀ j ∈ l, key i = key j

theorem chunks {l : List ι} (hs : l.Pairwise fun i j => key j ≤ key i) :
    ∃ r : List (List ι), r.flatten = l ∧ r.length = (occupied key l).card ∧
      ∀ u ∈ r, constant key u := by
  induction l with
  | nil => exact ⟨[],rfl,by simp [occupied],by simp⟩
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.pairwise_cons.mp hs
    obtain ⟨r,hr,hn,hc⟩ := ih hl
    by_cases he : key x ∈ occupied key l
    · obtain ⟨y,hy,heq⟩ := (mem_occupied key).mp he
      cases r with
      | nil => simp [← hr] at hy
      | cons a r =>
        have ha := hc a List.mem_cons_self
        cases a with
        | nil => exact (ha.1 rfl).elim
        | cons i u =>
          have hil : i ∈ l := by rw [← hr]; simp
          have hix : key i = key x := by
            refine le_antisymm (hx i hil) ?_
            rw [← hr,List.flatten_cons,List.cons_append] at hy hl
            rw [← heq]
            rcases List.mem_cons.mp hy with rfl|hy
            · exact le_rfl
            exact (List.pairwise_cons.mp hl).1 y hy
          have hall (j : ι) (hj : j ∈ x::i::u) : key j = key x := by
            rcases List.mem_cons.mp hj with rfl|hj
            · exact rfl
            exact (ha.2 j hj i List.mem_cons_self).trans hix
          refine ⟨(x::i::u)::r,?_,?_,?_⟩
          · simpa only [List.flatten_cons,List.cons_append] using congrArg (List.cons x) hr
          · rw [occupied_cons,insert_eq_of_mem he]
            exact hn
          · intro w hw
            rcases List.mem_cons.mp hw with rfl|hw
            · exact ⟨List.cons_ne_nil _ _,fun i hi j hj => (hall i hi).trans (hall j hj).symm⟩
            exact hc _ (List.mem_cons_of_mem _ hw)
    · refine ⟨[x]::r,by simp [hr],?_,?_⟩
      · rw [occupied_cons,card_insert_of_notMem he,List.length_cons,hn]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · simp [constant]
        exact hc _ hw

end
end SFM.BaseField.Runs
