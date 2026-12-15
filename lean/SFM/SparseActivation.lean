module
public import SFM.SparseSurveyBuild
public import SFM.BaseFieldTrial
import Mathlib.Tactic.Positivity

/-!
# A strip as an actual trial

The uniform threshold law is represented by the lengths of the strips.
Every positive-length strip has at least one mesh tick, so the dyadic
activation cutoff follows from the public grid. Its two exposure bounds
hold even on an input with zero total charge.
-/

@[expose] public section
namespace SFM.Sparse
open Finset Folds SlabSlack
noncomputable section

variable {ι : Type*} {q φ : ι → ℝ} {a b u t c δ ζ : ℝ} {G : Finset ℝ}
  {S : List (ℝ × ℝ)}

private theorem strip_length (h : Strips G a b δ u t S) :
    tally S (fun _ _ => 1) = t-u := by
  induction h with
  | nil => simp
  | cons e h ih =>
    rw [tally_cons,ih]
    ring

theorem lengths (h : Window G q φ c δ a b S) :
    (∑ j : Fin S.length, ((S.get j).2-(S.get j).1)) = b-a := by
  suffices hh : tally S (fun _ _ => 1) = b-a by
    simpa only [Repair.tally_eq_sum,mul_one] using hh
  induction h with
  | run _ hs => exact strip_length hs
  | join _ _ ih ij =>
    rw [tally_append,ih,ij]
    ring

private theorem strip_grid (h : Strips G a b δ u t S) {z : ℝ × ℝ} (hz : z ∈ S) :
    z.1 ∈ G ∧ z.2 ∈ G ∧ z.1 < z.2 := by
  induction h with
  | nil => simp at hz
  | cons e h ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨e.left, e.right, e.lt⟩
    · exact ih hz

theorem window_grid (h : Window G q φ c δ a b S) {z : ℝ × ℝ} (hz : z ∈ S) :
    z.1 ∈ G ∧ z.2 ∈ G ∧ z.1 < z.2 := by
  induction h with
  | run _ hs => exact strip_grid hs hz
  | join _ _ ih ij => exact (List.mem_append.mp hz).elim ih ij

namespace Parity.Plan

variable {K m k : ℕ} {R : ℕ → ℝ} {h : ℕ → ℕ} {D : Finset ι} {φ : ℕ → ι → ℝ}
  (P : Plan q φ K m h R ζ D δ k) (i : Families K) (u : Rows m)

abbrev Ticket := Fin (P.strips i u).length

def size (j : P.Ticket i u) := ((P.strips i u).get j).2 - ((P.strips i u).get j).1

theorem size_sum : ∑ j, P.size i u j = R i.1 :=
  (lengths (P.valid i u)).trans (width _ _ _)

theorem size_ge (j : P.Ticket i u) : ζ ≤ P.size i u j := by
  have hp := (P.deck.bands _ i.1.isLt).tick
  obtain ⟨hl,hr,he⟩ := window_grid (P.valid i u) (List.get_mem _ j)
  obtain ⟨a,_,ha⟩ := mem_image.mp hl
  obtain ⟨b,_,hb⟩ := mem_image.mp hr
  rw [← ha,← hb] at he
  have hh := (tick_increasing _ hp).lt_iff_lt.mp he
  have hh' : (a:ℝ) + 1 ≤ (b:ℝ) := by exact_mod_cast (show a+1 ≤ b from hh)
  unfold size
  rw [← ha,← hb,tick,tick]
  linarith only [mul_le_mul_of_nonneg_right hh' hp.le]

theorem size_pos (j : P.Ticket i u) : 0 < P.size i u j :=
  (P.deck.bands _ i.1.isLt).tick.trans_le (P.size_ge i u j)

def law : Law (P.Ticket i u) where
  support := univ
  prob j := P.size i u j / R i.1
  nonneg j _ := div_nonneg (P.size_pos i u j).le (P.deck.bands _ i.1.isLt).positive.le
  mass := by
    rw [← sum_div, P.size_sum, div_self (P.deck.bands _ i.1.isLt).positive.ne']

/-- All admissible dyadic exponents fit in this interval. -/
def cutoff (h : ℕ) := Nat.clog 2 (8*h)

theorem window_to_strip (j : P.Ticket i u) :
    2 * R i.1 ≤ 2^(cutoff (h i.1)) * P.size i u j := by
  have B := P.deck.bands _ i.1.isLt
  have hh : (8:ℝ) * h i.1 ≤ (2:ℝ)^(cutoff (h i.1)) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (8 * h i.1)
  have hw := mul_le_mul hh (P.size_ge i u j) B.tick.le (by positivity)
  linarith only [hw,B.period]

variable [Fintype ι] [DecidableEq ι] {f : Finset ι → ℝ}

def mass (f : Finset ι → ℝ) (j : P.Ticket i u) :=
  Folds.measured f q (φ i.1) ((P.strips i u).get j).1 ((P.strips i u).get j).2

theorem mass_nn (hf : IsSubmodular f) (j : P.Ticket i u) :
    0 ≤ P.mass i u f j := gap_nonneg hf _ _

theorem integral (f : Finset ι → ℝ) :
    P.survey.bill f i u = ∑ j, P.size i u j * P.mass i u f j :=
  Repair.tally_eq_sum _ _

theorem average (f : Finset ι → ℝ) :
    (P.law i u).mean (fun j => R i.1 * P.mass i u f j) = P.survey.bill f i u := by
  rw [P.integral]
  refine sum_congr rfl fun j _ => ?_
  change P.size i u j / R i.1 * (R i.1 * P.mass i u f j) = _
  rw [← mul_assoc, div_mul_cancel₀ _ (P.deck.bands _ i.1.isLt).positive.ne']

theorem nonneg (hf : IsSubmodular f) : 0 ≤ P.survey.bill f i u := by
  rw [P.integral]
  exact sum_nonneg fun j _ => mul_nonneg (P.size_pos i u j).le (P.mass_nn i u hf j)

theorem covers (hf : IsSubmodular f) (j : P.Ticket i u) :
    2 * R i.1 * P.mass i u f j ≤ 2^(cutoff (h i.1)) * P.survey.bill f i u := by
  have hh := mul_le_mul_of_nonneg_right (P.window_to_strip i u j) (P.mass_nn i u hf j)
  rw [mul_assoc ((2:ℝ)^_)] at hh
  rw [P.integral]
  exact hh.trans (mul_le_mul_of_nonneg_left (single_le_sum
    (fun y _ => mul_nonneg (P.size_pos i u y).le (P.mass_nn i u hf y)) (mem_univ j))
    (by positivity))

def profile (hf : IsSubmodular f) (hb : 0 < P.survey.bill f i u) :
    BaseField.Profile (P.Ticket i u) where
  μ := P.law i u
  h := R i.1
  pos := (P.deck.bands _ i.1.isLt).positive
  H := P.mass i u f
  nonneg j _ := P.mass_nn i u hf j
  b := P.survey.bill f i u
  integral := P.average i u f
  positive := hb

theorem profile_covers (hf : IsSubmodular f) (hb : 0 < P.survey.bill f i u) :
    (P.profile i u hf hb).Covers (cutoff (h i.1)) :=
  fun j _ => P.covers i u hf j

def acceptable (f : Finset ι → ℝ) (j : P.Ticket i u) :=
  P.survey.bill f i u ≤ 2 * R i.1 * P.mass i u f j

def probability (f : Finset ι → ℝ) (j : P.Ticket i u) :=
  BaseField.activation (cutoff (h i.1)) (P.survey.bill f i u) (2 * R i.1 * P.mass i u f j)

theorem exposure (hf : IsSubmodular f) {j : P.Ticket i u}
    (ha : P.acceptable i u f j) :
    P.survey.bill f i u / 2 ≤ 2 * R i.1 * P.probability i u f j * P.mass i u f j ∧
    2 * R i.1 * P.probability i u f j * P.mass i u f j ≤ P.survey.bill f i u := by
  have hb := BaseField.activation_bounds (P.nonneg i u hf) ha (P.covers i u hf j)
  rw [probability, mul_comm (2 * R i.1), mul_assoc]
  exact hb

theorem exists_ticket (hf : IsSubmodular f) : ∃ j, P.acceptable i u f j := by
  by_contra! h
  have hp := (P.deck.bands _ i.1.isLt).positive
  have hn : (univ : Finset (P.Ticket i u)).Nonempty :=
    nonempty_of_sum_ne_zero (P.size_sum i u |>.trans_ne hp.ne')
  have hsum := sum_lt_sum_of_nonempty hn fun j _ => mul_lt_mul_of_pos_left
    (lt_of_not_ge (h j)) (P.size_pos i u j)
  simp_rw [mul_left_comm (P.size i u _) (2 * R i.1)] at hsum
  rw [← mul_sum, ← sum_mul, P.size_sum, ← P.integral] at hsum
  linarith only [hsum, mul_nonneg (P.nonneg i u hf) hp.le]

end Parity.Plan
end
end SFM.Sparse
