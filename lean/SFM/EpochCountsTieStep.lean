module

public import SFM.EpochCountsTieCuts

/-!
# The next paid prefix of the stable key ordering
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave Runs Slots
open scoped Classical
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    (R : Scene α ι B Z) (P : Finset α) (l : List ι)

theorem cut_step {k : Key} {ks : List Key} {T : Finset α}
    (hs : (k::ks).Pairwise (· > ·)) (ht : T ∈ R.cuts P l)
    (hp : P ⊆ T) (hh : ∀ j ∈ k::ks, T ⊆ R.threshold P l j)
    (hr : ∀ i ∈ l, R.key i ∈ k::ks ∨ R.atom i ⊆ T) :
    let U := T ∪ cover R.atom (group R.key k l)
    U ∈ R.cuts P l ∧ P ⊆ U ∧ (∀ j ∈ ks, U ⊆ R.threshold P l j) ∧
      ∀ i ∈ l, R.key i ∈ ks ∨ R.atom i ⊆ U := by
  have h₀ : T ∪ cover R.atom (group R.key k l) = R.threshold P l k := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with h|h
      · exact hh _ List.mem_cons_self h
      obtain ⟨i,hi,hi'⟩ := (Slab.mem_cover_iff _ _ _).mp h
      obtain ⟨hil,hik⟩ := mem_group.mp hi
      exact (R.mem_cut P l k x).mpr (Or.inr ⟨i,hil,hik.ge,hi'⟩)
    · intro hx
      rcases (R.mem_cut P l k x).mp hx with h|⟨i,hi,hk,hx'⟩
      · exact mem_union_left _ (hp h)
      rcases hr i hi with hm|hm
      · rcases List.mem_cons.mp hm with he|he
        · exact mem_union_right _ ((Slab.mem_cover_iff _ _ _).mpr
            ⟨i,mem_group.mpr ⟨hi,he⟩,hx'⟩)
        exact ((List.pairwise_cons.mp hs).1 _ he |>.not_ge <| hk).elim
      exact mem_union_left _ (hm hx')
  refine ⟨?_,fun _ hx => mem_union_left _ (hp hx),?_,?_⟩
  · by_cases h : group R.key k l = []
    · simpa [h,cover] using ht
    · obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨hil,hik⟩ := mem_group.mp hi
      exact (R.mem_cuts P l _).mpr (Or.inr ⟨i,hil,by rw [hik,h₀]⟩)
  · intro j hj x hx
    rcases mem_union.mp hx with h|h
    · exact hh _ (List.mem_cons_of_mem _ hj) h
    obtain ⟨i,hi,hx'⟩ := (Slab.mem_cover_iff _ _ _).mp h
    obtain ⟨hil,hik⟩ := mem_group.mp hi
    exact (R.mem_cut P l _ _).mpr (Or.inr
      ⟨i,hil,((List.pairwise_cons.mp hs).1 j hj).le.trans_eq hik.symm,hx'⟩)
  · intro i hi
    rcases hr i hi with hm|hm
    · rcases List.mem_cons.mp hm with he|he
      · exact Or.inr (fun _ hx => mem_union_right _
          ((Slab.mem_cover_iff _ _ _).mpr ⟨i,mem_group.mpr ⟨hi,he⟩,hx⟩))
      exact Or.inl he
    exact Or.inr (fun _ hx => mem_union_left _ (hm hx))

theorem key_number {d N : ℕ} (hv : Small d N (R.Y ∘ R.label) l) (k : Key) :
    ∃ z : ℤ, |z| ≤ (N:ℤ) ∧
      ∀ i ∈ group R.key k l, (R.Y ∘ R.label) i = (z:ℝ) / (2:ℝ)^d := by
  by_cases h : group R.key k l = []
  · exact ⟨0,by simp,by simp [h]⟩
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨hil,hik⟩ := mem_group.mp hi
  obtain ⟨z,hz,hv'⟩ := hv _ hil
  refine ⟨z,hz,fun j hj => ?_⟩
  have he : R.key j = R.key i := (mem_group.mp hj).2.trans hik.symm
  exact ((Slots.key_eq.mp he).priority_eq R.h).trans hv'

end
end SFM.BaseField.Scene
