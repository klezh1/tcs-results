module

public import SFM.SignOracle
public import SFM.Kernels

/-!
# A single finite sign menu for the small exact subroutines

Fix the local ground set before seeing the input. For each projected
comparison include its integer coefficients restricted to each possible
set of paid addresses. Only the entry for the actual address set is used.
Coincident projected addresses contribute to the same coefficient.

The compiled plans use the unrounded observations of `Menu.exactProblem`.
They preserve the query history, answer and depth of the original plans,
with no ratio signals. The results concern a local table. They do not
construct the full adaptive policy or its cost certificate.
-/

@[expose] public section
namespace SFM.SignMenu

open Finset Kernels Transfer
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Physical address mask, address map, virtual mask and comparison. -/
abbrev Index (α : Type) [Fintype α] :=
  Finset (Finset α) × SignOracle.Projection α × Finset (Finset α) × Centerpoint.Test α

theorem finite_index (α : Type) [Fintype α] : Finite (Index α) := inferInstance

def menu (α : Type) [Fintype α] [DecidableEq α] : Menu (Finset α) (Index α) Empty where
  form i := ⟨0, fun S => if S ∈ i.1 then
    (SignOracle.testCoeff i.2.1 i.2.2.1 i.2.2.2 S : ℚ) else 0⟩
  ratio i := i.elim

abbrev Tree (α Y : Type) [Fintype α] := Plan (Finset α) (Menu.Signs (Index α)) Y

def observe (f : Finset α → ℝ) (H : List (Finset α)) :=
  ((menu α).exactProblem IsSubmodular).obs f H

def decode (H : List (Finset α)) (v : Menu.Signs (Index α)) : SignOracle.Reply α :=
  fun φ K b => !(v (H.toFinset, φ, K, b)).1

/-- Each required sign is supported, so the dummy value for an unavailable
comparison cannot be interpreted as a negative result. -/
theorem decode_observe (f : Finset α → ℝ) (H : List (Finset α)) :
    decode H (observe f H) = SignOracle.observe (SignOracle.tag f) H := by
  funext φ K b
  let i : Index α := (H.toFinset, φ, K, b)
  have hs : ((menu α).form i).Supported H := by
    intro a ha
    simp [menu, i, ha]
  have he : ((menu α).form i).eval f =
      ∑ S ∈ H.toFinset, (SignOracle.testCoeff φ K b S : ℝ) * f S := by
    unfold Form.eval
    dsimp only [menu, i]
    rw [Rat.cast_zero, zero_add]
    rw [← Finset.sum_subset (Finset.subset_univ H.toFinset) (f := fun S =>
      ((if S ∈ H.toFinset then (SignOracle.testCoeff φ K b S : ℚ) else 0 : ℚ) : ℝ) * f S)
      (by intro s _ hs; simp only [ite_eq_right hs, Rat.cast_zero, zero_mul])]
    apply Finset.sum_congr rfl
    intro s hs
    rw [ite_eq_left hs]
    norm_cast
  apply Bool.eq_iff_iff.mpr
  rw [SignOracle.observe_iff]
  change (!((menu α).restrictSigns H ((menu α).signs f) i).1) = true ↔ _
  simp only [Menu.restrictSigns, ite_eq_left hs, Menu.signs, he, Bool.not_eq_true',
    decide_eq_false_iff_not, not_le]

private theorem adapt {B R Y : Type} {d : ℕ} (obs : B → List (Finset α) → R)
    (tag : (Finset α → ℝ) → B) (read : List (Finset α) → Menu.Signs (Index α) → R)
    (hr : ∀ f H, read H (observe f H) = obs (tag f) H)
    (t : Plan (Finset α) R Y d) (H : List (Finset α)) :
    ∃ p : Tree α Y d, ∀ f,
      SignOracle.finish observe f H p = SignOracle.finish obs (tag f) H t := by
  induction t generalizing H with
  | output y => exact ⟨.output y, fun _ => rfl⟩
  | query q k ih =>
    refine ⟨.query q (fun v => (ih (read (q :: H) v) (q :: H)).choose), fun f => ?_⟩
    rw [SignOracle.finish, SignOracle.finish]
    rw [(ih (read (q :: H) (observe f (q :: H))) (q :: H)).choose_spec f, hr]

/-- A single sign list suffices for every projected-oracle tree on this ground set. -/
theorem compile {Y : Type} {d : ℕ} (t : SignOracle.Tree α Y d) (H : List (Finset α)) :
    ∃ p : Tree α Y d, ∀ f, SignOracle.finish observe f H p =
      SignOracle.finish SignOracle.observe (SignOracle.tag f) H t :=
  adapt SignOracle.observe SignOracle.tag decode decode_observe t H

/-- No normalization or minimizer-recognition oracle is needed. -/
theorem cubic_plan (α : Type) [Fintype α] [DecidableEq α] :
    ∃ p : Tree α (Finset α) ((Fintype.card α + 1) * (Fintype.card α ^ 2 + 1)),
      ∀ f, IsSubmodular f → IsMinimizer f (run observe f [] p) := by
  obtain ⟨t, ht⟩ := Centerpoint.cubic_plan α
  have h (f : Finset α → ℝ) (H : List (Finset α)) :
      decode H (observe f H) id H.toFinset = Centerpoint.observe (Centerpoint.tag f) H := by
    rw [decode_observe]
    exact SignOracle.virtual_reply f id H H (fun _ h => h)
  obtain ⟨p, hp⟩ := adapt Centerpoint.observe Centerpoint.tag
    (fun H v => decode H v id H.toFinset) h t []
  refine ⟨p, fun f hf => ?_⟩
  rw [← SignOracle.finish_run, hp f, SignOracle.finish_run]
  exact ht f hf

/-- The witnesses and the paid addresses suffice to recover every canonical
price via `SignOracle.Complete.evaluate_eq`. -/
theorem quartic_plan (r : Centerpoint.Ranking α) :
    ∃ p : Tree α (SignOracle.Witnesses α) (SignOracle.budget (Fintype.card α)),
      ∀ h, IsSubmodular h →
        let z := SignOracle.finish observe h [] p
        SignOracle.Complete r h z.1 z.2 := by
  obtain ⟨t, ht⟩ := SignOracle.sample_plan r
  obtain ⟨p, hp⟩ := compile t []
  refine ⟨p, fun h hh => ?_⟩
  rw [hp h]
  simpa only [SignOracle.queried, SignOracle.answer, SignOracle.finish_run] using ht h hh

end
end SFM.SignMenu
