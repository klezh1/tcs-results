module
public import SFM.SparseCutsSet

/-!
# Exterior comparisons on a segment with no supported label

Both signs of every freshly translated field are constant as masks.
The shared fields retain their exact values. The two strictness
conventions are independent and are handled by the last two cuts.
-/

@[expose] public section
namespace SFM.Sparse.Cuts
open Finset BaseField BaseField.Slots Widths
open scoped Classical
noncomputable section

variable {α Y X : Type} [Fintype α] {q : α → ℝ}
    {N : ℕ} {b u r x y : ℝ} {l : List α}

def Flat (c : Finset (α → Prop)) (l : List α) :=
  ∀ i ∈ l, ∀ j ∈ l, Holds c i j

omit [Fintype α] in
theorem flat_of {c : Finset (α → Prop)}
    (h : ∀ p ∈ c, ∀ i ∈ l, ∀ j ∈ l, p i ↔ p j) : Flat c l :=
  fun i hi j hj t ht => h t ht i hi j hj

theorem exterior {z z' : Y ⊕ X → α → ℝ} {F G F' G' : Finset α}
    (h : Flat (all q N b u r x y) l)
    (hf : ∀ i ∈ l, i ∈ F ↔ x < q i) (hg : ∀ i ∈ l, i ∈ G ↔ y ≤ q i)
    (hf' : UniformOn l F') (hg' : UniformOn l G')
    (ha : ∀ t : Y, ∀ i ∈ l, z (.inl t) i = r)
    (ha' : ∀ t : Y, ∀ i ∈ l, z' (.inl t) i = 0)
    (hs : ∀ t : X, ∀ i ∈ l, z (.inr t) i = z' (.inr t) i) :
    Slots.Exterior N b u q z F G q z' F' G' l := by
  refine ⟨fun i hi j hj => (hf i hi).trans ((lower (h i hi j hj)).trans (hf j hj).symm),
    fun i hi j hj => (hg i hi).trans ((upper (h i hi j hj)).trans (hg j hj).symm),
    hf',hg',?_⟩
  rintro ⟨⟨t|t,s⟩,k⟩
  · right
    constructor
    · intro i hi j hj
      cases s
      · simp only [masks,mem_upperSet,score,Bool.false_eq_true,ite_false,Pi.sub_apply,
          ha t i hi,ha t j hj]
        exact minus (h i hi j hj) k
      · simp only [masks,mem_upperSet,score,ite_true,Pi.add_apply,ha t i hi,ha t j hj]
        exact plus (h i hi j hj) k
    · intro i hi j hj
      cases s <;> simp only [masks,mem_upperSet,score,Bool.false_eq_true,ite_false,ite_true,
        Pi.sub_apply,Pi.add_apply,ha' t i hi,ha' t j hj,sub_zero,add_zero] <;>
        exact plain (h i hi j hj) k
  · left
    intro i hi
    cases s <;> simp only [masks,mem_upperSet,score,Bool.false_eq_true,ite_false,ite_true,
      Pi.sub_apply,Pi.add_apply,hs t i hi]

end
end SFM.Sparse.Cuts
