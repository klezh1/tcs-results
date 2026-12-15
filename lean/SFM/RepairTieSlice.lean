module

public import SFM.RepairTieEnergy

/-!
# The actual minor after collapsing or pinning labels

A public representative is chosen for each surviving atom. A cut on
the padded carrier uses the representative of a current atom to select
every birth label in that atom. On score masks all choices agree, so
the cut reads exactly the same address as the live quotient minor.
-/

@[expose] public section
namespace SFM.Repair.Tie

open Finset MeasuredSample Phases Phases.Scores Competitor
open scoped Classical
noncomputable section

variable {α β ι Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq ι] {s : Scores α (Signs Z)} {t : Scores ι (Signs Z)}
    {g : α → α} {o : α → Option ι} {T b : ℕ} {θ : ℝ}
    (hc : s.Collapse t T o) (hb : 0 < b) (ht : b < T)
    (hg : ∀ a i, o a = some i → o (g a) = some i)

def slice (p : ι → ℕ) (b : ℕ) (U : Finset ι) :=
  univ.filter fun i => b < p i ∨ p i = b ∧ i ∈ U

def quotient (s : Scores α (Signs Z)) (T : ℕ) (o : α → Option ι)
    (proj : Finset α → Finset β) (f : Table β) (U : Finset ι) :=
  f (proj (s.lift T o U)) - f (proj (s.lift T o ∅))

def part (p : ι → ℕ) (b : ℕ) (F : Table ι) (U : Finset ι) :=
  F (slice p b U) - F (slice p b ∅)

include hc hb ht
omit [Fintype ι] [DecidableEq α] [DecidableEq ι] in
theorem active {a : α} (ha : inside (live s θ b a)) : ∃ i, o a = some i := by
  have h := (live_inside _ _ _ _).mp ha
  cases he : o a with
  | none => have := hc.pin a he; omega
  | some i => exact ⟨i,rfl⟩

include hg in
omit [Fintype ι] [DecidableEq α] [DecidableEq ι] in
theorem internal (θ : ℝ) : Internal g (live s θ b) := by
  intro a ha
  obtain ⟨i, hi⟩ := active hc hb ht ha
  rw [live_inside, hc.pos _ _ (hg a i hi), ← hc.pos _ _ hi]
  exact (live_inside _ _ _ _).mp ha

theorem selection_eq {U : Finset α} {V : Finset ι}
    (hu : ∀ a i, o a = some i → (g a ∈ U ↔ i ∈ V)) (θ : ℝ) :
    selection g (live s θ b) U = s.lift T o (slice t.pos b V) := by
  ext a
  rw [selection, mem_union, precedingSet, domain, mem_filter, mem_filter, mem_filter,
    mem_lift]
  simp only [mem_univ, true_and, live_inside, live_before]
  cases he : o a with
  | none =>
    simp only [reduceCtorEq, and_false, exists_false, or_false]
    have := hc.pin a he
    omega
  | some i =>
    have hh : t.pos i ≠ T := (hc.live i).2.ne
    simp only [Option.some.injEq, hc.pos _ _ he, hu _ _ he, hh, false_or]
    simp [slice]

theorem eval_eq {U : Finset α} {V : Finset ι}
    (hu : ∀ a i, o a = some i → (g a ∈ U ↔ i ∈ V)) (θ : ℝ)
    (proj : Finset α → Finset β) (f : Table β) :
    table g (live s θ b) proj f U = part t.pos b (quotient s T o proj f) V := by
  have he : ∀ a i, o a = some i → (g a ∈ (∅ : Finset α) ↔ i ∈ (∅ : Finset ι)) := by simp
  rw [table, FiniteMenu.local_some, address, Function.comp_apply, Function.comp_apply,
    selection_eq hc hb ht hu, selection_eq hc hb ht he, part, quotient, quotient]
  ring

theorem width_eq {U : Finset α} {V : Finset ι}
    (hu : ∀ a i, o a = some i → (g a ∈ U ↔ i ∈ V)) (θ : ℝ)
    (proj : Finset α → Finset β) (f : Table β) :
    cutWidth (table g (live s θ b) proj f) U =
      cutWidth (part t.pos b (quotient s T o proj f)) V := by
  have he : ∀ a i, o a = some i → (g a ∈ (∅ : Finset α) ↔ i ∈ (∅ : Finset ι)) := by simp
  have hf : ∀ a i, o a = some i → (g a ∈ (univ : Finset α) ↔ i ∈ (univ : Finset ι)) := by simp
  have h' : ∀ a i, o a = some i → (g a ∈ Uᶜ ↔ i ∈ Vᶜ) := by
    intro a i ha
    rw [mem_compl, mem_compl, hu _ _ ha]
  rw [cutWidth, cutWidth, eval_eq hc hb ht hu, eval_eq hc hb ht h',
    eval_eq hc hb ht he, eval_eq hc hb ht hf]

end
end SFM.Repair.Tie
