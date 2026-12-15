module

public import SFM.InternalPriceIntervalOrder

/-!
# Attaching the intervening pieces without changing any prefix

All nonterminal windows absorb the gap immediately before them. The
last window also absorbs the suffix after it. Coincident empty
windows are permitted and retain their actual cut.
-/

@[expose] public section
namespace SFM.BaseField.Padding
open Finset Slab Interleave InternalPrice SampleGrid
open scoped Classical
noncomputable section

variable {α ι W : Type}
  (E : W → List ι) (u v : W → List ι) (l : List ι)

variable [DecidableEq W] [DecidableEq α] (A : ι → Finset α)

theorem start_congr {p q : W → List ι} {ls : List W}
    (h : ∀ w ∈ ls, p w = q w) (j : W) :
    Pieces.start A p ls j = Pieces.start A q ls j := by
  unfold Pieces.start
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    rw [before,before,h i List.mem_cons_self,ih (fun k hk => h _ (List.mem_cons_of_mem _ hk))]

theorem fill (h : ∀ w, l = u w ++ E w ++ v w) {ls : List W}
    (hn : ls.Nodup) (ho : ls.Pairwise (ordered E u)) (he : ls ≠ [])
    (z : List ι) (hz : ∀ w ∈ ls, z <+: u w) :
    ∃ a b : W → List ι, z ++ ls.flatMap (padded a E b) = l ∧
      ∀ w ∈ ls, cover A (u w) = cover A z ∪ Pieces.start A (padded a E b) ls w ∪ cover A (a w) := by
  induction ls generalizing z with
  | nil => exact (he rfl).elim
  | cons i ls ih =>
    obtain ⟨d,hd⟩ := hz i List.mem_cons_self
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hw,ho⟩ := List.pairwise_cons.mp ho
    by_cases ht : ls = []
    · subst ls
      refine ⟨fun _ => d,fun _ => v i,?_,?_⟩
      · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,padded]
        rw [← List.append_assoc,← List.append_assoc,hd,← h]
      · intro w hw
        rw [List.mem_singleton.mp hw,← hd]
        simp only [cover_append,Pieces.start,before,↓reduceIte,union_empty]
    obtain ⟨a,b,hs,hp⟩ := ih hn ho ht (u i ++ E i) hw
    let x := fun w => if i = w then d else a w
    let y := fun w => if i = w then [] else b w
    have htail (w) (hw : w ∈ ls) : padded x E y w = padded a E b w := by
      have hne : i ≠ w := by rintro rfl; exact hi hw
      simp only [padded,x,y,hne,↓reduceIte]
    have hhead : padded x E y i = d ++ E i := by simp [padded,x,y]
    refine ⟨x,y,?_,?_⟩
    · rw [List.flatMap_cons,hhead,List.flatMap_congr htail,← List.append_assoc,
        ← List.append_assoc,hd,hs]
    · intro w hm
      rcases List.mem_cons.mp hm with rfl | hw'
      · rw [← hd]
        simp only [cover_append,Pieces.start,before,↓reduceIte,union_empty,x]
      · have hne : i ≠ w := by rintro rfl; exact hi hw'
        have hstart : Pieces.start A (padded x E y) (i :: ls) w =
            cover A (d ++ E i) ∪ Pieces.start A (padded a E b) ls w := by
          change before _ _ _ = _
          rw [before,ite_eq_right hne,hhead]
          exact congrArg (cover A (d ++ E i) ∪ ·) (start_congr A htail w)
        rw [hp w hw',hstart,← hd]
        simp only [cover_append,x,hne,↓reduceIte,union_assoc]

end
end SFM.BaseField.Padding
