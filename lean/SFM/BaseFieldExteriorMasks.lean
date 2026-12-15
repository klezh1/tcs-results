module

public import SFM.BaseFieldOrderLocal

/-!
# Comparison data on an untouched segment

Each changed mask is constant on the segment before and after an update.
Its contribution to every tally difference is zero. The two distinguished
masks can also change their common values.
-/

@[expose] public section
namespace SFM.BaseField.Slots
open Finset
noncomputable section

variable {α Z : Type} [DecidableEq α] {l m : List α} {F G F' G' : Finset α}

def UniformOn (l : List α) (F : Finset α) :=
  ∀ i ∈ l, ∀ j ∈ l, i ∈ F ↔ j ∈ F

def CompatibleOn (l : List α) (F F' : Finset α) :=
  (∀ i ∈ l, i ∈ F ↔ i ∈ F') ∨ UniformOn l F ∧ UniformOn l F'

omit [DecidableEq α] in
theorem UniformOn.subset (h : UniformOn l F) (hm : m ⊆ l) : UniformOn m F :=
  fun i hi j hj => h i (hm hi) j (hm hj)

omit [DecidableEq α] in
theorem CompatibleOn.subset (h : CompatibleOn l F F') (hm : m ⊆ l) :
    CompatibleOn m F F' :=
  h.imp (fun ha i hi => ha i (hm hi)) (fun ha => ⟨ha.1.subset hm,ha.2.subset hm⟩)

theorem UniformOn.cat (h : UniformOn l F) (g : UniformOn l G)
    (i : α) (hi : i ∈ l) (j : α) (hj : j ∈ l) :
    category F G i = category F G j := by
  simp only [category,h i hi j hj,g i hi j hj]

variable [Fintype α] {N : ℕ} {b u : ℝ} {q q' : α → ℝ} {z z' : Z → α → ℝ}

structure Exterior (N : ℕ) (b u : ℝ) (q : α → ℝ) (z : Z → α → ℝ)
    (F G : Finset α) (q' : α → ℝ) (z' : Z → α → ℝ)
    (F' G' : Finset α) (l : List α) : Prop where
  left : UniformOn l F
  right : UniformOn l G
  left' : UniformOn l F'
  right' : UniformOn l G'
  masks : ∀ w, CompatibleOn l (Slots.masks N b u q z w) (Slots.masks N b u q' z' w)

namespace Exterior
variable (e : Exterior N b u q z F G q' z' F' G' l)
include e

omit [DecidableEq α] in
theorem subset (h : m ⊆ l) : Exterior N b u q z F G q' z' F' G' m :=
  ⟨e.left.subset h,e.right.subset h,e.left'.subset h,e.right'.subset h,
    fun w => (e.masks w).subset h⟩

variable [Fintype Z]

theorem offset (i : α) (hi : i ∈ l) (j : α) (hj : j ∈ l) :
    tally N b u q z i + tally N b u q' z' j =
      tally N b u q z j + tally N b u q' z' i := by
  simp only [tally,CountSort.count,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  rcases e.masks w with he | ⟨hu,hv⟩
  · simp only [he i hi,he j hj,add_comm]
  · simp only [hu i hi j hj,hv i hi j hj]

theorem compare (i : α) (hi : i ∈ l) (j : α) (hj : j ∈ l) :
    key N b u q z F G i < key N b u q z F G j ↔
      key N b u q' z' F' G' i < key N b u q' z' F' G' j := by
  simp only [key_lt,invertedPair,e.left.cat e.right i hi j hj,
    e.left'.cat e.right' i hi j hj,lt_self_iff_false,false_or,true_and]
  have he := e.offset i hi j hj
  omega

theorem sorted :
    Runs.order (key N b u q z F G) (keys N b u q z F G) l =
      Runs.order (key N b u q' z' F' G') (keys N b u q' z' F' G') l :=
  Runs.order_congr keys_ordered keys_ordered (fun i _ => keys_mem i)
    (fun i _ => keys_mem i) e.compare

end Exterior
end
end SFM.BaseField.Slots
