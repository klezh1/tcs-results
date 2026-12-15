module

public import SFM.PriceTransportModel

/-!
# Paying for all count and tie measurements of the absolute sampler

The installed catalogue is phase-independent. Every later trial
uses only the current physical masks, tie code addresses, and count
prefixes on the two live boundary bins. The history is shared across
levels and phases.
-/

@[expose] public section
namespace SFM.PriceTransport.Model

open Finset MeasuredSample Repair Repair.Phases Repair.Phases.Scores
open scoped Classical
noncomputable section

variable {α β γ ι Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder γ]
    (A : Model α β γ ι Z)

def installed (n : ℕ) : Finset (Finset β) :=
  (A.before n).stored A.proj ∪ Tie.stock (A.before n) A.priority A.resolve A.proj

def initialBook (N : ℕ) := (range (N+1)).biUnion A.installed

def required (n : ℕ) (t : ℝ) : Finset (Finset β) :=
  ((A.before n).current A.proj t ∪ (A.after n).fringe A.top t A.images) ∪
    Tie.batch (A.before n) t A.priority A.resolve A.proj

def phaseBook (N : ℕ) (t : ℝ) := (range (N+1)).biUnion fun n => A.required n t
def phaseBooks (N : ℕ) (Θ : Finset ℝ) := Θ.biUnion (A.phaseBook N)

variable {A} {n N : ℕ} {t : ℝ} {h : History β} {Θ : Finset ℝ}

theorem required_ready (hl : 0 ≤ t) (hu : t ≤ 1)
    (hp : A.required n t ⊆ h.toFinset) :
    (A.after n).Covers A.images t h.toFinset ∧
      Tie.batch (A.before n) t A.priority A.resolve A.proj ⊆ h.toFinset := by
  obtain ⟨h₁,h₂⟩ := union_subset_iff.mp hp
  obtain ⟨h₃,h₄⟩ := union_subset_iff.mp h₁
  have h₅ : (A.before n).Covers A.proj t h.toFinset :=
    fun l i c => h₃ (covers_now (A.old_balanced n) A.proj hl hu l i c)
  exact ⟨(A.collapse n).cover (A.old_balanced n) (A.balanced n) (A.plain n) hl hu h₅ h₄,h₂⟩

theorem phase_ready (hl : 0 ≤ t) (hu : t ≤ 1) (hn : n ≤ N)
    (hp : A.phaseBook N t ⊆ h.toFinset) :
    (A.after n).Covers A.images t h.toFinset ∧
      Tie.batch (A.before n) t A.priority A.resolve A.proj ⊆ h.toFinset :=
  required_ready hl hu (biUnion_paid hp (mem_range.mpr (Nat.lt_succ_of_le hn)))

theorem simultaneous (A : Model α β γ ι Z) (N : ℕ) (Θ : Finset ℝ)
    (h : History β) (hr : ∀ t ∈ Θ, 0 ≤ t ∧ t ≤ 1) :
    let l := extend h (A.phaseBooks N Θ)
    ∀ t ∈ Θ, ∀ n ≤ N, (A.after n).Covers A.images t l.toFinset ∧
      Tie.batch (A.before n) t A.priority A.resolve A.proj ⊆ l.toFinset :=
  fun t ht _ hn => phase_ready (hr t ht).1 (hr t ht).2 hn
    (biUnion_paid (extend_contains h (A.phaseBooks N Θ)) ht)

theorem initial_paid (hn : n ≤ N) (hp : A.initialBook N ⊆ h.toFinset) :
    (A.before n).stored A.proj ⊆ h.toFinset ∧
      Tie.stock (A.before n) A.priority A.resolve A.proj ⊆ h.toFinset :=
  union_subset_iff.mp (biUnion_paid hp (mem_range.mpr (Nat.lt_succ_of_le hn)))

theorem initial_look (n : ℕ) (A : Model α β γ ι Z) (t : ℝ)
    (hp : A.installed n ⊆ h.toFinset) :
    (fresh h (A.required n t)).length ≤ 2 * readerBudget Z := by
  have hse : A.required n t \ A.installed n ⊆ (A.after n).fringe A.top t A.images := by
    intro q hq
    obtain ⟨hq,hn⟩ := mem_sdiff.mp hq
    rcases mem_union.mp hq with hx|hx
    · rcases mem_union.mp hx with h₁|h₁
      · exact (hn (mem_union_left _ ((A.before n).current_subset _ _ h₁))).elim
      exact h₁
    exact (hn (mem_union_right _ ((A.before n).available .tie
      (Tie.reader Z A.priority A.resolve A.proj) _ hx))).elim
  exact (fresh_bound hp).trans ((card_le_card hse).trans
    (fringe_cost (A.balanced n) _ _ _))

end
end SFM.PriceTransport.Model
