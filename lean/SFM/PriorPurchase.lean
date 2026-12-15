module

public import SFM.PriorPart
public import SFM.RepairBatch

/-!
# Paying for the deterministic prefix

Costs are on the same scale at every station. If neither a reset
nor a new bundle is required, this scale is zero. The list bought by
each part must then be empty, so its certificate is already available.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}

variable {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
    {E E' : Epoch g ι} {f d : File s G ι C g} {B : Type} [Fintype B]
    {u v : Desk T G ι C} {hu : u.positive} {hn : 2 ≤ n}

variable {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}

namespace Station
variable {R : Station L M π hn t u hu b E f K} {A P : Part T G ι C} {x y : ℝ}
    {l m : List (SetAt n)}

lemma budget_nonneg (π : Input n ι) (u : Desk T G ι C) (hu : u.positive) (b : ℕ)
    (E : Epoch g ι) (f : File s G ι C g) : 0 ≤ budget π u hu b E f := by
  obtain ⟨z,hz⟩ := f.registers.integer (target π) b u.data.past.time (u.rows hu) E
  have hp : 0 ≤ f.registers.price (target π) b u.data.past.time (u.rows hu) E := by
    unfold Registers.price
    split <;> norm_num
  rw [budget,Refresh.fee,hz]
  refine add_nonneg (add_nonneg (mul_nonneg (s.nn _) (Nat.cast_nonneg _))
    (mul_nonneg (mul_nonneg (s.nn _) (s.nn _)) hp)) ?_
  unfold Refresh.reserved
  split
  · exact mul_nonneg (mul_nonneg (by norm_num) (s.nn _)) (s.nn _)
  · exact le_rfl

lemma budget_zero (R : Station L M π hn t u hu b E f K)
    (ha : ¬Refresh.active π b u.data.past.time (u.rows hu) E f) :
    budget π u hu b E f = 0 := by
  have h := Refresh.inactive π b u.data.past.time (u.rows hu) E f ha
  have hw : f.cache ≠ none := fun hh => ha (Refresh.starts _ _ _ _ _ _ (R.work.watch.mp hh))
  rw [budget,Refresh.fee,h.1,Registers.price,ite_eq_right h.2,Refresh.reserved,ite_eq_right hw]
  ring

lemma Purchase.pair (h : R.Purchase A x l) (h' : R.Purchase P y m) :
    R.Purchase (A.pair P) (x+y) (l ++ m) := by
  refine ⟨?_,?_⟩
  · rw [List.length_append,Nat.cast_add,add_mul]
    exact add_le_add h.cost h'.cost
  · intro v hv hl hp
    have h₁ : l ⊆ v.paid := fun _ h => hl (List.mem_append.mpr (.inl h))
    have h₂ : m ⊆ v.paid := fun _ h => hl (List.mem_append.mpr (.inr h))
    exact ⟨h.pays hv h₁ hp,h'.pays hv h₂ hp⟩

lemma Buys.pair (h : R.Buys A x) (h' : R.Buys P y) : R.Buys (A.pair P) (x+y) := by
  obtain ⟨_,hl⟩ := h
  obtain ⟨_,hm⟩ := h'
  exact ⟨_,hl.pair hm⟩

lemma Buys.weaken (h : R.Buys A x) (hxy : x ≤ y) : R.Buys A y := by
  obtain ⟨l,hl⟩ := h
  exact ⟨l,hl.cost.trans (mul_le_mul_of_nonneg_right hxy (budget_nonneg _ _ _ _ _ _)),hl.pays⟩

lemma Buys.free (h : R.Buys A x) (ha : ¬Refresh.active π b u.data.past.time (u.rows hu) E f) :
    A.paid u b E R.nextFile := by
  obtain ⟨l,hl⟩ := h
  have hz := hl.cost
  rw [R.budget_zero ha,mul_zero] at hz
  have he : l = [] := List.eq_nil_of_length_eq_zero
    (Nat.eq_zero_of_le_zero (by exact_mod_cast hz))
  subst l
  exact hl.pays (List.Subset.refl _) (by simp) (fun _ => id)

lemma Purchase.bought (h : R.Purchase A x l) {c : C g} (hp : u.paid ⊆ v.paid)
    (hl : l ⊆ v.paid) (hs : ∀ i, 0 < v.weight i → 0 < u.weight i) :
    A.paid v b E (Refresh.updated b E f hu K R.center.checked c) :=
  A.extend (h.pays hp hl hs) rfl rfl rfl rfl rfl (fun _ => id) (List.Subset.refl _) (fun _ => id)

end Station
end
end SFM.Prior.Control
