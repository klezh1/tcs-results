module

public import SFM.RepairPriceGeometry

/-!
# All projected count queries with a simultaneous bill

One set of original addresses supports every future phase of one level.
After changes it suffices to ask for the records of the selected phases.
The statement holds without any distributional assumptions about those
selections, the submodular input, or the projected minor.
-/

@[expose] public section
namespace SFM.Repair.Phases.Scores

open Finset LiveProgress
open scoped Classical
noncomputable section

variable {α Z : Type*} [Fintype α] [Fintype Z] [DecidableEq α]
  {Q : Type} [DecidableEq Q] {s t : Scores α (Signs Z)}
  {U : Finset α} {K T D C : ℕ} {θ δ : ℝ} {p p' : α → ℕ} {z z' : Z → α → ℝ}

def stored (s : Scores α (Signs Z)) (proj : Finset α → Q) :=
  s.cache (countRead proj) (countRead proj)

def current (s : Scores α (Signs Z)) (proj : Finset α → Q) (θ : ℝ) :=
  s.atPhase .tie (countRead proj) (residue s.K θ) ∪
    s.atPhase .bin (countRead proj) (residue s.K θ)

def Covers (s : Scores α (Signs Z)) (proj : Finset α → Q) (θ : ℝ) (req : Finset Q) :=
  ∀ (l : Level) (i : α) (c : ℕ), proj (s.physical l θ (s.raw l θ i) c) ∈ req

theorem covers_now (h : s.Balanced) (proj : Finset α → Q)
    (hl : 0 ≤ θ) (hu : θ ≤ 1) : s.Covers proj θ (s.current proj θ) := by
  intro l i c
  cases l
  · exact mem_union_left _ (physical_mem h hl hu .tie proj i c)
  · exact mem_union_right _ (physical_mem h hl hu .bin proj i c)

omit [DecidableEq α] in
theorem current_subset (s : Scores α (Signs Z)) (proj : Finset α → Q) (θ : ℝ) :
    s.current proj θ ⊆ s.stored proj :=
  union_subset_union (s.available .tie _ _) (s.available .bin _ _)

theorem covers_all (h : s.Balanced) (proj : Finset α → Q) (hl : 0 ≤ θ) (hu : θ ≤ 1) :
    s.Covers proj θ (s.stored proj) :=
  fun l i c => s.current_subset proj θ (covers_now h proj hl hu l i c)

def readerBudget (Z : Type*) [Fintype Z] := Fintype.card Z * 8 + 2

omit [DecidableEq α] in
theorem stored_cost (h : s.Balanced) (proj : Finset α → Q)
    (he : s.allEvents.card ≤ s.sites.card + Fintype.card (Signs Z) * (2 * s.sites.card + T)) :
    (s.stored proj).card ≤ levelBound s.sites.card T (Fintype.card (Signs Z)) (readerBudget Z) :=
  s.cache_size (countRead proj) (countRead proj)
    (fun b _ S _ => s.read_bound h proj .tie b S)
    (fun b _ S _ => s.read_bound h proj .bin b S) he

omit [DecidableEq α] in
theorem repaired_cost (h : Stable s t U) (ht : t.Balanced) (proj : Finset α → Q)
    (hp : ∀ i, 1 ≤ s.plain i) (hl : 0 ≤ θ) (hu : θ ≤ 1)
    (hc : ∀ a b, |s.plain a - s.plain b| * s.K ≤ (C : ℝ) * displacement a b)
    (hd : ∀ i ∈ U, displacement (s.pos i) (t.pos i) ≤ D)
    {history : List Q} (hpaid : s.stored proj ⊆ history.toFinset) :
    (fresh history (t.current proj θ)).length ≤
      U.card * (D+1) * ((C+2)*readerBudget Z) := by
  rw [current, ← h.K]
  exact phase_repair h (h.K.symm ▸ ht.positive) hp hl hu hc hd
    (countRead proj) (countRead proj) hpaid (fun b _ => t.read_bound ht proj .tie b _)
    (fun b _ => t.read_bound ht proj .bin b _)

theorem first_counts (hK : 0 < K) (hδ : 0 ≤ δ)
    (hs : ∀ j i, -2 ≤ score z (center δ p) j i ∧ score z (center δ p) j i ≤ 2)
    (D : Z → Finset α) (a b : Z → ℝ)
    (hz : ∀ j i, i ∉ D j → z j i = a j ∨ z j i = b j)
    (hd : ∀ j, (D j).card ≤ T) (proj : Finset α → Q) :
    let s := ordered K δ p z
    (s.stored proj).card ≤ levelBound (univ.image p).card T
        (Fintype.card (Signs Z)) (readerBudget Z) ∧
      ∀ θ, 0 ≤ θ → θ ≤ 1 → s.Covers proj θ (s.stored proj) := by
  have h := ordered_balanced hK hδ hs
  exact ⟨stored_cost h proj (ordered_events K δ p D a b hz hd), fun _ => covers_all h proj⟩

theorem repair_counts (hK : 0 < K) (hδ : 0 ≤ δ)
    (hs : ∀ j i, -2 ≤ score z' (center δ p') j i ∧ score z' (center δ p') j i ≤ 2)
    (hp : ∀ i ∉ U, p i = p' i) (hz : ∀ i ∉ U, ∀ k, z k i = z' k i)
    (hl : 0 ≤ θ) (hu : θ ≤ 1) (hc : δ * K ≤ 4 * C)
    (hd : ∀ i ∈ U, displacement (p i) (p' i) ≤ D)
    (proj : Finset α → Q) {history : List Q}
    (hpaid : (ordered K δ p z).stored proj ⊆ history.toFinset) :
    let t := ordered K δ p' z'
    (fresh history (t.current proj θ)).length ≤
      U.card * (D+1) * ((C+2)*readerBudget Z) ∧
    t.Covers proj θ (extend history (t.current proj θ)).toFinset := by
  have h := ordered_balanced hK hδ hs
  exact ⟨repaired_cost (ordered_stable K δ hp hz) h proj (ordered_plain K hδ p z)
    hl hu (plain_lip hδ hc p z) hd hpaid,
    fun l i c => extend_contains _ _ (covers_now h proj hl hu l i c)⟩

end
end SFM.Repair.Phases.Scores
