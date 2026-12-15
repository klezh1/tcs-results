module

public import SFM.RepairPriceStore
public import SFM.RepairMeasuredPartial

/-!
# Expanding the selected minor of a bin

Each tie inside a bin has the prefix it had in the original site
order, including every label in a strictly earlier bin. Thus the
cumulative tie measurements required for sampling a correction are
literally the global addresses already purchased.
-/

@[expose] public section
namespace SFM.Repair.Phases.Scores

open Finset MeasuredSample PriceTransport
open scoped Classical
noncomputable section

variable {α ι Z : Type*} {θ : ℝ} {s : Scores α (Signs Z)} {b : ℕ} {e : ι ↪ α}

def InBin (s : Scores α (Signs Z)) (θ : ℝ) (e : ι ↪ α) (b : ℕ) : Prop :=
  ∀ a, (∃ i, e i = a) ↔ s.raw .bin θ a = b

theorem InBin.mem (h : s.InBin θ e b) (i : ι) : s.raw .bin θ (e i) = b :=
  (h _).mp ⟨i, rfl⟩

theorem InBin.higher (h : s.InBin θ e b) (hp : Monotone s.plain)
    {a : α} (ha : b < s.raw .bin θ a) (i : ι) : s.pos (e i) < s.pos a := by
  by_contra! hn
  have he : s.raw .bin θ a ≤ s.raw .bin θ (e i) :=
    Mesh.key_mono (hp hn) _ _
  exact ha.not_ge (he.trans_eq (h.mem i))

theorem InBin.later (h : s.InBin θ e b) (hp : Monotone s.plain)
    {a : α} {i : ι} (ha : s.pos (e i) ≤ s.pos a) : b ≤ s.raw .bin θ a :=
  (h.mem i).symm.le.trans (Mesh.key_mono (hp ha) _ _)

variable [Fintype α] [Fintype ι] [Fintype Z] [DecidableEq α] [DecidableEq ι]

def restrictCount (s : Scores α (Signs Z)) (θ : ℝ) (e : ι ↪ α) :=
  CountSort.count (s.masks θ) ∘ e

def restrictMasks (s : Scores α (Signs Z)) (θ : ℝ) (e : ι ↪ α)
    (a : Signs Z × Fin (2*s.K)) := univ.filter fun i => e i ∈ s.masks θ a

theorem restrict_count_eq (s : Scores α (Signs Z)) (θ : ℝ) (e : ι ↪ α) :
    s.restrictCount θ e = CountSort.count (s.restrictMasks θ e) := by
  funext i
  simp only [restrictCount, Function.comp_apply, CountSort.count, restrictMasks,
    mem_filter, mem_univ, true_and]

omit [DecidableEq ι] in
theorem InBin.upper (h : s.InBin θ e b) (c : ℕ) :
    earlier (s.raw .bin θ) b ∪ (CountSort.top (s.restrictCount θ e) c).map e =
      s.physical .bin θ b c := by
  ext a
  simp only [earlier, physical, mem_union, mem_inter, mem_filter, mem_univ, true_and,
    mem_map, CountSort.mem_top, restrictCount, Function.comp_apply]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨h.mem i, hi⟩
  · rintro ⟨ha, hc⟩
    obtain ⟨i, rfl⟩ := (h a).mpr ha
    exact ⟨i, hc, rfl⟩

theorem InBin.tie (h : s.InBin θ e b) (hp : Monotone s.plain) (i : ι) (c : ℕ) :
    earlier (s.raw .bin θ) b ∪
      (through (s.pos ∘ e) (s.restrictCount θ e) (s.pos (e i)) c).map e =
        s.physical .tie θ (s.pos (e i)) c := by
  ext a
  simp only [through, earlier, physical, mem_union, mem_inter, mem_filter, mem_univ, true_and,
    mem_map, CountSort.mem_top, restrictCount, Function.comp_apply]
  change b < s.raw .bin θ a ∨
    (∃ j, (s.pos (e i) < s.pos (e j) ∨ s.pos (e i) = s.pos (e j) ∧
      c ≤ CountSort.count (s.masks θ) (e j)) ∧ e j = a) ↔
    s.pos (e i) < s.pos a ∨ s.pos a = s.pos (e i) ∧ c ≤ CountSort.count (s.masks θ) a
  constructor
  · rintro (ha | ⟨j, hj, rfl⟩)
    · exact Or.inl (h.higher hp ha i)
    exact hj.imp_right (fun ⟨he, hc⟩ => ⟨he.symm, hc⟩)
  · intro ha
    have h₁ : s.pos (e i) ≤ s.pos a := ha.elim le_of_lt fun h => h.1.symm.le
    rcases (h.later hp h₁).eq_or_lt with he | he
    · obtain ⟨j, rfl⟩ := (h a).mpr he.symm
      exact Or.inr ⟨j, ha.imp_right (fun ⟨h, hc⟩ => ⟨h.symm, hc⟩), rfl⟩
    exact Or.inl he

end
end SFM.Repair.Phases.Scores
