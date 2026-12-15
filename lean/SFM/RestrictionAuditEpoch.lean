module

public import SFM.RestrictionAuditQuotient

/-!
# Hidden support and conditional identifications

The epoch remembers birth labels even after temporary restrictions.
Shrinking the hidden event never conditions the public posterior. The
guard on its mass precedes the use of any conditional distance.
-/

@[expose] public section
namespace SFM.RestrictionAudit

open Finset Movement
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} {g : Ground n}

structure Epoch (g : Ground n) (ι : Type) where
  live : Ground g.size
  keep : ι → Prop

namespace Epoch

def start (g : Ground n) (ι : Type) : Epoch g ι := ⟨Ground.start g.size, fun _ => True⟩

variable (E : Epoch g ι) (X : ι → Finset (Fin n))

def restriction := g.refine E.live

/-- Each temporary coordinate is a representative of a birth class. -/
def birth (g : Ground n) (X : ι → Finset (Fin n)) := fun a => g.project (X a)

theorem birth_bit (i : Index g.size) (a : ι) :
    bits (birth g X) i a = bits X (g.origin i) a := g.project_bit _ _

/-- The permanent and temporary invariants have different supports. -/
def Valid (w : ι → ℝ) : Prop :=
  ∀ a, 0 < w a → E.keep a → Retains E.live.labels (birth g X a)

theorem start_valid (w : ι → ℝ) : (start g ι).Valid X w :=
  fun _ _ _ => retains_original _

theorem Valid.restrict {w v : ι → ℝ} (h : E.Valid X w)
    (hv : ∀ i, 0 < v i → 0 < w i) : E.Valid X v :=
  fun i hi => h i (hv i hi)

theorem Valid.retains {w : ι → ℝ} (h : E.Valid X w) (hg : g.Valid w X) (i : ι)
    (hi : 0 < w i) (hk : E.keep i) : Retains E.restriction.labels (X i) :=
  g.refine_retains _ (hg i hi) (h i hi hk)

theorem solved {w : ι → ℝ} (f : ι → Finset (Fin n) → ℝ)
    (h : E.Valid (fun i => designated (f i)) w)
    (hg : g.Valid w (fun i => designated (f i))) (he : E.live.size = 0) :
    ∀ i, 0 < w i → E.keep i → IsMinimizer (f i) (expand E.restriction.labels ∅) :=
  fun i hi hk => E.restriction.fixed he (h.retains _ _ hg i hi hk)

/-- An exclusion by a filter preserves the conditional invariant. -/
def shrink (G : ι → Prop) : Epoch g ι := ⟨E.live, fun i => E.keep i ∧ G i⟩

theorem shrink_valid {w : ι → ℝ} (h : E.Valid X w) (G : ι → Prop) :
    (E.shrink G).Valid X w := fun i hi hk => h i hi hk.1

variable (m : Ground.Move E.live)

def next : Epoch g ι := ⟨m.next, fun a => E.keep a ∧ m.agrees (birth g X a)⟩

theorem next_nested (i : ι) (h : (E.next X m).keep i) : E.keep i := h.1

theorem next_valid {w : ι → ℝ} (h : E.Valid X w) :
    (E.next X m).Valid X w :=
  fun a ha hk => m.keep (h a ha hk.1) hk.2

theorem next_size : (E.next X m).live.size + 1 = E.live.size := m.next_size

theorem erased (i : ι) : E.keep i ∧ ¬(E.next X m).keep i ↔
    E.keep i ∧ bits (birth g X) m.edge.1 i ≠ bits (birth g X) m.edge.2 i := by
  change E.keep i ∧ ¬(E.keep i ∧ m.agrees (birth g X i)) ↔ E.keep i ∧ ¬m.agrees (birth g X i)
  tauto

section
variable [Fintype ι] (μ : Resample.Law ι)

def admitted (s : Budget.Scale) := 1 - prob μ.p E.keep ≤ s.p (-31360000)

theorem retained_half (s : Budget.Scale) (h : E.admitted μ s) :
    1 / 2 ≤ prob μ.p E.keep := by
  unfold admitted at h
  linarith only [h, s.small (show (-31360000 : ℤ) < 0 by decide)]

theorem retained_pos (s : Budget.Scale) (h : E.admitted μ s) :
    0 < prob μ.p E.keep :=
  lt_of_lt_of_le (by norm_num) (E.retained_half μ s h)

theorem excluded : prob μ.p (fun i => ¬ E.keep i) = 1 - prob μ.p E.keep := by
  apply eq_sub_iff_add_eq.mpr
  rw [prob, prob, ← sum_add_distrib, ← μ.total]
  exact sum_congr rfl fun i _ => by by_cases h : E.keep i <;> simp [flag, h]

/-- Unnormalized birth pair weight, with the *current* hidden event. -/
def joint (i j : Index g.size) := gap E.keep (bits (birth g X) i) (bits (birth g X) j) μ.p

def distance (i j : Index g.size) := E.joint X μ i j / prob μ.p E.keep

theorem symmetric (i j : Index g.size) : E.distance X μ i j = E.distance X μ j i := by
  rw [distance, distance, joint, joint, gap_eq, gap_eq]
  congr 1
  exact congrArg (prob μ.p) (funext fun _ => propext (and_congr_right fun _ => ne_comm))

theorem fixed (hz : 0 < prob μ.p E.keep) {b c : Bool} (h : b ≠ c) :
    E.distance X μ (.inl b) (.inl c) = 1 := by
  rw [distance, joint, gap_eq]
  simp only [bits, bit, h, ne_eq, not_false_eq_true, and_true, div_self hz.ne']

def Stable (s : Budget.Scale) := E.live.Separated (E.distance X μ) (s.p (-32000064))

def Cheap (s : Budget.Scale) := E.distance X μ m.edge.1 m.edge.2 < s.p (-32000064)

theorem conditional (s : Budget.Scale) (ha : E.admitted μ s) :
    E.Stable X μ s ∨ ∃ m : Ground.Move E.live, E.Cheap X m μ s := by
  refine E.live.separate_or_move _ _ (E.symmetric X μ) ?_
  intro b c h
  rw [E.fixed X μ (E.retained_pos μ s ha) h, ← s.pzero]
  exact s.mono (by decide)

theorem erased_price : prob μ.p (fun i => E.keep i ∧ ¬(E.next X m).keep i) =
    E.joint X μ m.edge.1 m.edge.2 := by
  rw [joint, gap_eq]
  exact congrArg (prob μ.p) (funext fun i => propext (E.erased X m i))

theorem bound (s : Budget.Scale) (ha : E.admitted μ s) (hc : E.Cheap X m μ s) :
    prob μ.p (fun i => E.keep i ∧ ¬(E.next X m).keep i) ≤ s.p (-32000064) := by
  rw [E.erased_price X m μ]
  have h := (div_lt_iff₀ (E.retained_pos μ s ha)).mp hc
  exact h.le.trans (mul_le_of_le_one_right (s.nn _) (prob_le_one μ.nonneg μ.total _))

end

end Epoch

end
end SFM.RestrictionAudit
