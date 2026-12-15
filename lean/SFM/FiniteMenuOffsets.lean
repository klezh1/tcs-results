module

public import SFM.FiniteMenuLocal

/-!
# Subroutines with a different paid affine correction at every address

For local residual minimization, each call to the local table needs one
fresh physical address. All corrections are linear in already paid entries.
The returned plan never receives their real magnitudes. It uses the signs
of the corrected tests, which are themselves measured affine forms.
-/

@[expose] public section
namespace SFM.FiniteMenu

open Finset Kernels Transfer
open scoped Classical
noncomputable section

variable {P Q I J Y : Type} [Fintype P] {k : List P} {h : List Q} {F : Finset (Form Q)}

def correction (ψ : P → Form Q) (a : Form P) : Form Q :=
  ⟨∑ p, a.coeff p * (ψ p).constant, fun q => ∑ p, a.coeff p * (ψ p).coeff q⟩

def corrected (φ : P → Q) (ψ : P → Form Q) (a : Form P) : Form Q :=
  (push φ a).combine (correction ψ a) 1 (-1)

theorem corrected_supported {a : Form P} {φ : P → Q} {ψ : P → Form Q}
    (ha : a.Supported k) (hk : ∀ p ∈ k, φ p ∈ h) (hs : ∀ p, (ψ p).Supported h) :
    (corrected φ ψ a).Supported h := by
  apply Form.combine_supported (push_supported ha hk)
  intro q hq
  exact sum_eq_zero fun p _ => by rw [hs p q hq, mul_zero]

section
variable [Fintype Q]

theorem eval_correction (ψ : P → Form Q) (a : Form P) (x : Q → ℝ) :
    (correction ψ a).eval x = ∑ p, (a.coeff p : ℝ) * (ψ p).eval x := by
  simp only [Form.eval, correction, Rat.cast_sum, Rat.cast_mul, mul_add,
    sum_mul, mul_sum, mul_assoc, sum_add_distrib]
  rw [sum_comm]

theorem eval_corrected (φ : P → Q) (ψ : P → Form Q) (a : Form P) (x : Q → ℝ) :
    (corrected φ ψ a).eval x = a.eval (fun p => x (φ p) - (ψ p).eval x) := by
  rw [corrected, Form.eval_combine, eval_push, eval_correction, Rat.cast_one, Rat.cast_neg]
  simp only [Form.eval, Function.comp_apply, mul_sub, sum_sub_distrib]
  ring

end

def comparisons [Fintype I] (M : Menu P I J) (φ : P → Q) (ψ : P → Form Q) :=
  listForms fun i => corrected φ ψ (M.form i)

theorem corrected_plan [Fintype Q] [Fintype I] {d : ℕ} (M : Menu P I J)
    (φ : P → Q) (ψ : P → Form Q) (hc : comparisons M φ ψ ⊆ F)
    (k : List P) (t : Plan P (Menu.Signs I) Y d) :
    ∃ p : Plan Q (Menu.Signs ↥F) Y d, ∀ (x : Q → ℝ) (h : List Q),
      (∀ a ∈ k, φ a ∈ h) → (∀ a, (ψ a).Supported h) →
      let l := SignOracle.finish (fun y h => M.restrictSigns h (M.signs y))
        (fun a => x (φ a) - (ψ a).eval x) k t
      let r := SignOracle.finish (observe F) x h p
      r.2 = l.2 ∧ ∀ a ∈ l.1, φ a ∈ r.1 := by
  induction t generalizing k with
  | output y => exact ⟨.output y, fun _ _ hk _ => ⟨rfl,hk⟩⟩
  | query a next ih =>
    have mem (i : I) : corrected φ ψ (M.form i) ∈ F := hc (mem_listForms _ i)
    let decode (v : Menu.Signs ↥F) : Menu.Signs I := fun i =>
      if (M.form i).Supported (a :: k) then v ⟨_, mem i⟩ else (false,false)
    let branch := fun v => (ih (decode v) (a :: k)).choose
    refine ⟨.query (φ a) branch, fun x h hk hs => ?_⟩
    let y := fun p => x (φ p) - (ψ p).eval x
    have hk' := Projected.extend (p := a) hk
    have hs' (i : P) : (ψ i).Supported (φ a :: h) :=
      support_mono (hs i) (fun _ ht => List.mem_cons_of_mem _ ht)
    have he : decode (observe F x (φ a :: h)) =
        M.restrictSigns (a :: k) (M.signs y) := by
      funext i
      by_cases ha : (M.form i).Supported (a :: k)
      · dsimp only [decode]
        rw [ite_eq_left ha, observe_form (mem i) (corrected_supported ha hk' hs'),
          eval_corrected]
        simp only [Menu.restrictSigns, ite_eq_left ha, Menu.signs, y]
      · simp [decode, Menu.restrictSigns, ha]
    have ht := (ih (decode (observe F x (φ a :: h))) (a :: k)).choose_spec
      x (φ a :: h) hk' hs'
    rw [SignOracle.finish, SignOracle.finish]
    change _ = (SignOracle.finish _ y (a :: k) (next (M.restrictSigns (a :: k)
      (M.signs y)))).2 ∧ ∀ _ ∈ (SignOracle.finish _ y (a :: k)
        (next (M.restrictSigns (a :: k) (M.signs y)))).1, _
    rw [← he]
    exact ht

/-- A finite list suffices simultaneously for all physical histories
and real inputs. The correction for every virtual address must be paid
at the start, including those not eventually visited by the plan. -/
theorem corrected_minimum {β : Type} [Fintype β] [DecidableEq β] [Fintype Q]
    (φ : Finset β → Q) (ψ : Finset β → Form Q) :
    ∃ L : Finset (Form Q), ∀ F : Finset (Form Q), L ⊆ F →
      ∃ p : Plan Q (Menu.Signs ↥F) (Finset β)
        ((Fintype.card β + 1) * (Fintype.card β ^ 2 + 1)),
        ∀ (x : Q → ℝ) (h : List Q), (∀ a, (ψ a).Supported h) →
          IsSubmodular (fun a => x (φ a) - (ψ a).eval x) →
          IsMinimizer (fun a => x (φ a) - (ψ a).eval x)
            (SignOracle.finish (observe F) x h p).2 := by
  let : Fintype (SignMenu.Index β) := Fintype.ofFinite _
  refine ⟨comparisons (SignMenu.menu β) φ ψ, fun F hF => ?_⟩
  obtain ⟨p, hp⟩ := SignMenu.cubic_plan β
  obtain ⟨t, ht⟩ := corrected_plan (SignMenu.menu β) φ ψ hF [] p
  refine ⟨t, fun x h hs hx => ?_⟩
  rw [(ht x h (by simp) hs).1, SignOracle.finish_run]
  exact hp _ hx

end
end SFM.FiniteMenu
