module
public import SFM.EpochCountsSupports
public import SFM.EpochCover

/-!
# Marks caused by removals and by zero classes

The estimates use the law of the whole experiment. A separate slot can
be used for each epoch, distance band and choice of comparison type.
In particular, comparisons with a fixed endpoint need not form a
matching across different real labels. The hard count in that case
is the number of disagreements against that fixed bit.
-/

@[expose] public section
namespace SFM.EpochCounts

open Finset Movement Resample Information Ticks Ticks.History Budget
open scoped Classical
noncomputable section

variable {Ω T E R I Z : Type*} [Fintype Ω] [Fintype I] {s : Scale} {μ : Law Ω}

/-- Each activated slot compares one pair in the given birth band. The
hard bound is a pathwise statement about actual disagreements, with no
independence required of the choice of slots. -/
structure RemovedBand (μ : Law Ω) (I Z : Type*) [Fintype I] (s : Scale)
    (lost : Ω → Prop) where
  choices : Epoch.Selections Ω I Z
  split : I → Ω → Prop
  keep : I → Ω → Prop
  scale : ℝ
  pos : 0 < scale
  hard : ∀ a, 0 < μ.p a →
    ∑ i, flag (choices.hit split i) a ≤ s.p 32001000 * scale
  nested : ∀ i a, choices.active i a → ¬keep i a → lost a
  lower : ∀ i a, 0 < μ.p a → choices.active i a →
    s.p (-960000) * (scale / 2) ≤
      prob (kernel μ (choices.view i) a) (fun z => split i z ∧ ¬keep i z)

/-- Either a failed marking test at its birth distance, or a new
exceptional pair on a live ordinary visit, meets the same lower bound. -/
theorem lower_of_trigger (s : Scale) (p : Ω → ℝ) (D G : Ω → Prop) {v d : ℝ}
    (hband : v / 2 ≤ d) (hd : 0 ≤ d)
    (h : s.p (-960000) * d < prob p (fun z => D z ∧ ¬G z) ∨
      (9 / 10 * d ≤ prob p D ∧ prob p (fun z => D z ∧ G z) < d / 2)) :
    s.p (-960000) * (v / 2) ≤ prob p (fun z => D z ∧ ¬G z) := by
  apply (mul_le_mul_of_nonneg_left hband (s.nn (-960000))).trans
  rcases h with h | ⟨h₁,h₂⟩
  · exact h.le
  have he : prob p D = prob p (fun z => D z ∧ G z) + prob p (fun z => D z ∧ ¬G z) := by
    unfold prob
    rw [← sum_add_distrib]
    exact sum_congr rfl fun z _ => by by_cases hg : G z <;> simp [flag, hg]
  linarith only [h₁, h₂, he, hd, mul_le_mul_of_nonneg_right
    (s.small (show (-960000:ℤ) < 0 by decide)) hd]

theorem RemovedBand.expected {loss : Ω → Prop} (B : RemovedBand μ I Z s loss) :
    avg μ B.choices.tally ≤ s.p 32961001 * prob μ.p loss := by
  have h := (B.choices.lower μ (fun i z => B.split i z ∧ ¬B.keep i z) B.lower).trans
    (B.choices.removed_risk μ B.split B.keep loss B.hard B.nested)
  change s.p (-960000) * (B.scale / 2) * avg μ B.choices.tally ≤ _ at h
  apply le_of_mul_le_mul_left _ (mul_pos (s.positive (-960000)) (half_pos B.pos))
  refine h.trans ?_
  have hs : 2 * s.p 32001000 ≤ s.p (-960000) * s.p 32961001 := by
    rw [s.mul]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 32) (s.nn _)).trans
      (s.step_le (by decide))
  linarith only [mul_le_mul_of_nonneg_right hs
    (mul_nonneg B.pos.le (prob_nonneg μ.nonneg loss))]

variable [Fintype R] [Fintype E]

/-- The total count of all removal events across epochs. -/
def removed (μ : Law Ω) (loss : E → Ω → Prop) := ∑ e, prob μ.p (loss e)

theorem removed_nn (μ : Law Ω) (loss : E → Ω → Prop) : 0 ≤ removed μ loss :=
  sum_nonneg fun _ _ => prob_nonneg μ.nonneg _

variable {loss : E → Ω → Prop} (B : ∀ e, R → RemovedBand μ I Z s (loss e))

def tally (a : Ω) := ∑ e, ∑ j, (B e j).choices.tally a

theorem tally_nn (a : Ω) : 0 ≤ tally B a :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => by unfold flag; split <;> simp

theorem tally_expected (hR : (Fintype.card R : ℝ) ≤ s.p 1000) :
    avg μ (tally B) ≤ s.p 32962001 * removed μ loss := by
  unfold tally
  simp only [avg_sum]
  unfold removed
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  refine (sum_le_sum fun j _ => (B e j).expected).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hR (s.nn _)).trans_eq (s.mul _ _))
    (prob_nonneg μ.nonneg _)

variable {L : Type*}

/-- The type L may include the birth ordinal as a coordinate. A zero
class can only grow, and every pair in that class is covered. At most
one of its elements is outside the final cover. -/
structure ZeroClasses (C S : Finset L) where
  label : L → L
  nontrivial : ∀ x ∈ S, ∃ y, x ≠ y ∧ label x = label y
  covered : ∀ x y, x ≠ y → label x = label y → x ∈ C ∨ y ∈ C

theorem ZeroClasses.bound {C S : Finset L} (ZC : ZeroClasses C S) :
    S.card ≤ 2 * C.card := by
  have pick (x : ↥(S \ C)) : ∃ y : C, ZC.label x = ZC.label y := by
    obtain ⟨hs, hn⟩ := mem_sdiff.mp x.property
    obtain ⟨y, hy, he⟩ := ZC.nontrivial _ hs
    exact ⟨⟨y, (ZC.covered _ _ hy he).resolve_left hn⟩, he⟩
  choose f hf using pick
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    by_contra h
    have hg := hf x
    rw [he] at hg
    exact (ZC.covered _ _ h (hg.trans (hf y).symm)).elim
      (mem_sdiff.mp x.property).2 (mem_sdiff.mp y.property).2
  have h₁ := card_le_card_of_injective hinj
  have h₂ := card_le_card (inter_subset_right (s₁ := S) (s₂ := C))
  have h₃ := card_sdiff_add_card_inter S C
  omega

end
end SFM.EpochCounts
