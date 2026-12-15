module

public import SFM.BaseFieldChange

/-!
# Local comparison words independent of global list bounds

The payment for an admissible merge is proportional to the actual
length of its word. Minimizing this length gives a selection that does
not inspect the number of keys in the surrounding window.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport Slots
open scoped Classical
noncomputable section

section
variable {X : Type*}

def shortest (P : List X → Prop) : List X :=
  if h : ∃ n : ℕ, ∃ a : List X, P a ∧ a.length = n then
    (Nat.find_spec h).choose
  else []

theorem shortest_valid {P : List X → Prop} {a : List X} (ha : P a) :
    P (shortest P) ∧ (shortest P).length ≤ a.length := by
  have h : ∃ n : ℕ, ∃ a : List X, P a ∧ a.length = n := ⟨_,a,ha,rfl⟩
  rw [shortest,dite_eq_left h]
  exact ⟨(Nat.find_spec h).choose_spec.1,
    (Nat.find_spec h).choose_spec.2.le.trans (Nat.find_min' h ⟨a,ha,rfl⟩)⟩

theorem shortest_empty {P : List X → Prop} (h : P []) : shortest P = [] :=
  List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (shortest_valid h).2)

end

variable {α ι B Z Z' : Type} [DecidableEq α] [Fintype B] [DecidableEq B]
    [Fintype Z] [Fintype Z'] {R : Scene α ι B Z} {P : Finset α}
    {l m u v w : List ι} {k : ℕ}

def Comparison (R : Scene α ι B Z) (P : Finset α) (u v : List ι)
    (a : List (Instruction α ι)) :=
  R.Ready a ∧ Ledger R.atom P u v a ∧ ∀ f, IsSubmodular f →
    R.Drop f P u v ∧ bill R.atom f a ≤ (a.length:ℝ) * R.coefficient * R.residual f P u

theorem Comparison.idle (R : Scene α ι B Z) (P : Finset α) (u : List ι) :
    R.Comparison P u u [] := by
  refine ⟨.empty,.idle,?_⟩
  intro f _
  simp [Drop,bill]

theorem Comparison.join {a b : List (Instruction α ι)}
    (h : R.Comparison P u v a) (g : R.Comparison P v w b) :
    R.Comparison P u w (a ++ b) := by
  refine ⟨h.1.append g.1,h.2.1.join g.2.1,?_⟩
  intro f hf
  obtain ⟨hl,hb⟩ := h.2.2 f hf
  obtain ⟨hr,hc⟩ := g.2.2 f hf
  refine ⟨hl.join hr,?_⟩
  rw [bill_append,List.length_append,Nat.cast_add,add_mul,add_mul]
  exact add_le_add hb (hc.trans (mul_le_mul_of_nonneg_left hl.decreases
    (mul_nonneg (Nat.cast_nonneg _) R.coefficient_nn)))

theorem one_comparison (h : R.Merge P 1 u v) :
    ∃ a, R.Comparison P u v a ∧ a.length ≤ 1 := by
  obtain ⟨a,hr,hl,hn,hc⟩ := h
  refine ⟨a,⟨hr,hl,?_⟩,hn⟩
  intro f hf
  refine ⟨(hc f hf).2.1,?_⟩
  rcases a with _ | ⟨i,t⟩
  · simp [bill]
  · rw [show (i :: t).length = 1 by simpa using hn]
    exact (hc f hf).2.2

variable [Nonempty Z]

theorem scheduled_comparison (h : Runs.Schedule R.key (R.q ∘ R.label) k u v)
    (hs : R.Segment P u) : ∃ a, R.Comparison P u v a ∧ a.length ≤ k := by
  induction h with
  | idle k u => exact ⟨[],Comparison.idle _ _ _,Nat.zero_le _⟩
  | move pre post hi hj hl hr ho hk => exact one_comparison (move hi hj hl hr ho hk hs)
  | join h _ ih ik =>
    obtain ⟨a,ha,na⟩ := ih hs
    obtain ⟨b,hb,nb⟩ := ik (hs.perm h.perm)
    exact ⟨a ++ b,ha.join hb,by rw [List.length_append]; exact Nat.add_le_add na nb⟩

def mergeAt (R : Scene α ι B Z) (P : Finset α) (l m : List ι) :=
  shortest (R.Comparison P (R.sorted l ++ R.sorted m) (R.sorted (l ++ m)))

theorem mergeAt_ok (hs : R.Segment P (l ++ m)) (ho : R.Ordered (l ++ m)) :
    R.Comparison P (R.sorted l ++ R.sorted m) (R.sorted (l ++ m)) (R.mergeAt P l m) ∧
      (R.mergeAt P l m).length ≤ R.keys.length ^ 2 := by
  obtain ⟨a,ha,hn⟩ := scheduled_comparison
    (Runs.Schedule.merge R.key keys_ordered ho.split.2.2)
    (hs.perm ((R.sorted_perm l).append (R.sorted_perm m)))
  exact ⟨(shortest_valid ha).1,(shortest_valid ha).2.trans hn⟩

theorem mergeAt_valid (hs : R.Segment P (l ++ m)) (ho : R.Ordered (l ++ m)) :
    R.Ready (R.mergeAt P l m) ∧
    Ledger R.atom P (R.sorted l ++ R.sorted m) (R.sorted (l ++ m)) (R.mergeAt P l m) ∧
    (R.mergeAt P l m).length ≤ R.keys.length ^ 2 ∧
    ∀ f, IsSubmodular f →
      R.residual f P (R.sorted (l ++ m)) ≤ R.residual f P (R.sorted l ++ R.sorted m) ∧
      R.Drop f P (R.sorted l ++ R.sorted m) (R.sorted (l ++ m)) ∧
      bill R.atom f (R.mergeAt P l m) ≤ ((R.keys.length ^ 2 : ℕ) : ℝ) *
        R.coefficient * R.residual f P (R.sorted l ++ R.sorted m) := by
  obtain ⟨⟨hr,hl,hu⟩,hn⟩ := mergeAt_ok hs ho
  refine ⟨hr,hl,hn,?_⟩
  intro f hf
  obtain ⟨hd,hb⟩ := hu f hf
  refine ⟨hd.decreases,hd,hb.trans ?_⟩
  have h := hs.perm ((R.sorted_perm l).append (R.sorted_perm m))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) R.coefficient_nn) (h.residual_nn hf)

omit [Nonempty Z] in
theorem mergeAt_idle (h : R.sorted l ++ R.sorted m = R.sorted (l ++ m)) :
    R.mergeAt P l m = [] := by
  unfold mergeAt
  rw [h]
  exact shortest_empty (Comparison.idle _ _ _)

end
end SFM.BaseField.Scene
