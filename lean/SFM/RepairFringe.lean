module

public import SFM.RepairPins

/-!
# The two boundary bins on the current quotient

An occupied exact tie cannot contain a pin. Bins on the two ends
can contain pins even if every live label is strictly interior.
Requerying both ends costs two short lists of count thresholds.
-/

@[expose] public section
namespace SFM.Repair.Phases.Scores

open Finset
open scoped Classical
noncomputable section

variable {α ι Z : Type*} {Q : Type} {s : Scores α (Signs Z)} {t : Scores ι (Signs Z)}
    {T : ℕ} {g : α → Option ι} {θ : ℝ} [Fintype α] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq ι] [DecidableEq Q]
    {proj : Finset α → Q} {h : Finset Q}

def edgeReads (t : Scores ι (Signs Z)) (θ : ℝ) (π : Finset ι → Q) (b : ℕ) :=
  let j := b + t.shift .bin θ
  countRead π j (t.entry .bin j (t.state (residue t.K θ)))

def fringe (t : Scores ι (Signs Z)) (T : ℕ) (θ : ℝ) (π : Finset ι → Q) :=
  t.edgeReads θ π (t.rawAt .bin θ 0) ∪ t.edgeReads θ π (t.rawAt .bin θ T)

omit [DecidableEq ι] in
theorem fringe_cost (ht : t.Balanced) (T : ℕ) (θ : ℝ) (π : Finset ι → Q) :
    (t.fringe T θ π).card ≤ 2 * readerBudget Z := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (t.read_bound ht π .bin _ _)
    (t.read_bound ht π .bin _ _))

theorem edge_mem (ht : t.Balanced) (hl : 0 ≤ θ) (hu : θ ≤ 1)
    (π : Finset ι → Q) (b c : ℕ) :
    π (t.physical .bin θ b c) ∈ t.edgeReads θ π b := by
  rw [physical_eq ht hl hu]
  exact countRead_mem _ _ (b + t.shift .bin θ) _

omit [Fintype α] [Fintype ι] [Fintype Z] [DecidableEq α] [DecidableEq ι] in
theorem Collapse.site_eq (hc : s.Collapse t T g) (l : Level) (θ : ℝ) (p : ℕ) :
    s.rawAt l θ p = t.rawAt l θ p := by
  cases l <;> simp only [rawAt, hc.plain, hc.period]

theorem Collapse.cover (hc : s.Collapse t T g) (hs : s.Balanced) (ht : t.Balanced)
    (hp : Monotone t.plain) (hl : 0 ≤ θ) (hu : θ ≤ 1)
    (ho : s.Covers proj θ h)
    (he : t.fringe T θ (proj ∘ s.lift T g) ⊆ h) :
    t.Covers (proj ∘ s.lift T g) θ h := by
  intro l i c
  obtain ⟨a, ha⟩ := hc.onto i
  have h₀ : t.rawAt l θ 0 ≤ t.raw l θ i :=
    (rawAt_mono hp l θ (hc.live i).1.le).trans_eq (t.rawAt_eq l θ i).symm
  have hT : t.raw l θ i ≤ t.rawAt l θ T :=
    (t.rawAt_eq l θ i).le.trans (rawAt_mono hp l θ (hc.live i).2.le)
  rcases h₀.eq_or_lt with lo|lo
  · cases l
    · exact ((hc.live i).1.ne lo).elim
    · rw [← lo]
      exact he (mem_union_left _ (edge_mem ht hl hu _ _ _))
  rcases hT.eq_or_lt with hi|hi
  · cases l
    · exact ((hc.live i).2.ne hi).elim
    · rw [hi]
      exact he (mem_union_right _ (edge_mem ht hl hu _ _ _))
  rw [Function.comp_apply, hc.transfer hs ht hl l
    ((hc.site_eq _ _ _).trans_lt lo) (hi.trans_eq (hc.site_eq _ _ _).symm), ← hc.raw_eq ha]
  exact ho _ _ _

theorem Collapse.refresh (hc : s.Collapse t T g) (hs : s.Balanced) (ht : t.Balanced)
    (hp : Monotone t.plain) (hl : 0 ≤ θ) (hu : θ ≤ 1) (proj : Finset α → Q)
    (hist : List Q) :
    let π := proj ∘ s.lift T g
    let req := s.current proj θ ∪ t.fringe T θ π
    (fresh hist req).length ≤ (fresh hist (s.current proj θ)).length + 2 * readerBudget Z ∧
      t.Covers π θ (extend hist req).toFinset :=
  ⟨(fresh_union _ _ _).trans (Nat.add_le_add_left
    ((fresh_card _ _).trans (fringe_cost ht _ _ _)) _),
    hc.cover hs ht hp hl hu (fun l i c =>
      extend_contains _ _ (mem_union_left _ (covers_now hs proj hl hu l i c)))
      (fun _ h => extend_contains _ _ (mem_union_right _ h))⟩

end
end SFM.Repair.Phases.Scores
