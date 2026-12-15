module

public import SFM.RepairPrepend
public import SFM.RepairPanels

/-!
# Projecting the phase catalogue through identifications and pins

A birth label either belongs to a current atom or is now pinned.
The atoms need no common carrier between successive visits. The new
class label has the same signatures at every member. A pin is wholly
in the prefix or wholly outside except possibly in one of two boundary
bins. A fresh call at each distinct count in those bins suffices.
-/

@[expose] public section
namespace SFM.Repair.Phases.Scores

open Finset PriceTransport
open scoped Classical
noncomputable section

variable {α ι Z : Type*} {Q : Type} {s : Scores α (Signs Z)} {t : Scores ι (Signs Z)}
    {T : ℕ} {g : α → Option ι} {θ : ℝ}

structure Collapse (s : Scores α (Signs Z)) (t : Scores ι (Signs Z))
    (T : ℕ) (g : α → Option ι) : Prop where
  onto : ∀ j, ∃ a, g a = some j
  pos : ∀ a j, g a = some j → s.pos a = t.pos j
  fields : ∀ a j, g a = some j → ∀ k, s.signed k a = t.signed k j
  pin : ∀ a, g a = none → s.pos a = 0 ∨ s.pos a = T
  live : ∀ i, 0 < t.pos i ∧ t.pos i < T
  period : s.K = t.K
  plain : s.plain = t.plain

def rawAt (s : Scores α (Signs Z)) (l : Level) (θ : ℝ) (p : ℕ) : ℕ :=
  match l with
  | .tie => p
  | .bin => Mesh.key (s.plain p) θ s.K

theorem rawAt_mono (h : Monotone s.plain) (l : Level) (θ : ℝ) :
    Monotone (s.rawAt l θ) := by
  intro a b hab
  cases l
  · exact hab
  · exact Mesh.key_mono (h hab) θ s.K

theorem rawAt_eq (s : Scores α (Signs Z)) (l : Level) (θ : ℝ) (i : α) :
    s.raw l θ i = s.rawAt l θ (s.pos i) := by cases l <;> rfl

theorem Collapse.raw_eq (h : s.Collapse t T g) {a : α} {j : ι} (ha : g a = some j)
    (l : Level) (θ : ℝ) : s.raw l θ a = t.raw l θ j := by
  cases l <;> simp only [raw, h.pos a j ha, h.plain, h.period]

variable [Fintype α] [Fintype ι] [Fintype Z] [DecidableEq α] [DecidableEq ι]

def lift (s : Scores α (Signs Z)) (T : ℕ) (g : α → Option ι) (U : Finset ι) :=
  univ.filter fun a => s.pos a = T ∨ ∃ i ∈ U, g a = some i

omit [Fintype ι] [Fintype Z] [DecidableEq α] in
theorem mem_lift (s : Scores α (Signs Z)) (T : ℕ) (g : α → Option ι) (U : Finset ι)
    (a : α) : a ∈ s.lift T g U ↔ s.pos a = T ∨ ∃ i ∈ U, g a = some i := by
  simp [lift]

theorem Collapse.cnt (h : s.Collapse t T g) (hs : s.Balanced) (ht : t.Balanced)
    (hl : 0 ≤ θ) {a : α} {i : ι} (ha : g a = some i) :
    CountSort.count (s.masks θ) a = CountSort.count (t.masks θ) i := by
  rw [raw_count hs hl, raw_count ht hl, h.period]
  exact sum_congr rfl fun k _ => by rw [h.fields a i ha k]

theorem Collapse.transfer (h : s.Collapse t T g) (hs : s.Balanced) (ht : t.Balanced)
    (hl : 0 ≤ θ) (l : Level) {b : ℕ}
    (h₀ : s.rawAt l θ 0 < b) (hT : b < s.rawAt l θ T) (c : ℕ) :
    s.lift T g (t.physical l θ b c) = s.physical l θ b c := by
  ext a
  rw [mem_lift]
  cases hg : g a with
  | none =>
    simp only [physical, mem_union, mem_inter, mem_filter, mem_univ, true_and,
      reduceCtorEq, and_false, exists_false, or_false]
    rw [rawAt_eq s l θ a]
    rcases h.pin a hg with he|he
    · have hne : (0:ℕ) ≠ T := fun e => by rw [e] at h₀; omega
      rw [he]
      exact iff_of_false hne (by omega)
    · rw [he]
      exact iff_of_true rfl (Or.inl hT)
  | some i =>
    have hne : s.pos a ≠ T := by rw [h.pos _ _ hg]; exact (h.live i).2.ne
    simp only [physical, mem_union, mem_inter, mem_filter, mem_univ, true_and, hne,
      false_or, Option.some.injEq, CountSort.mem_top, h.raw_eq hg, h.cnt hs ht hl hg]
    simp

omit [Fintype ι] [Fintype Z] in
theorem lift_union (s : Scores α (Signs Z)) (T : ℕ) (g : α → Option ι)
    (U V : Finset ι) : s.lift T g (U ∪ V) = s.lift T g U ∪ s.lift T g V := by
  ext a
  rw [mem_union, mem_lift, mem_lift, mem_lift]
  cases g a <;> simp [mem_union]
  tauto

omit [Fintype ι] [Fintype Z] in
theorem lift_inter (s : Scores α (Signs Z)) (T : ℕ) (g : α → Option ι)
    (U V : Finset ι) : s.lift T g (U ∩ V) = s.lift T g U ∩ s.lift T g V := by
  ext a
  rw [mem_inter, mem_lift, mem_lift, mem_lift]
  cases g a <;> simp [mem_inter]
  tauto

omit [Fintype ι] [Fintype Z] in
theorem lift_submodular (s : Scores α (Signs Z)) (T : ℕ) (g : α → Option ι)
    {β : Type*} {proj : Finset α → Finset β} {f : Finset β → ℝ}
    (hf : IsSubmodular (f ∘ proj)) :
    IsSubmodular (f ∘ (proj ∘ s.lift T g)) := by
  intro U V
  simp only [Function.comp_apply, lift_inter, lift_union]
  exact hf _ _

end
end SFM.Repair.Phases.Scores
