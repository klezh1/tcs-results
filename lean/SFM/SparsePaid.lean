module
public import SFM.SparseReadings
public import SFM.FiniteMenuTrialScale
public import SFM.LiveProgressObservation
import Mathlib.Tactic.Positivity

/-!
# Charging and reading the actual strip forms

Both comparisons use the same positive unit ζ. A total bill divided by
ζ is a sum of integer-weighted four-corner differences. A trial's twice
mass divided by ζ is a single four-corner difference of weight 8h.
The four addresses can refer to any translated, normalized table.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset Widths Folds Repair Kernels FiniteMenu LiveProgress SlabSlack
open scoped Classical
noncomputable section

variable {ι Q : Type}
  {q : ι → ℝ} {K m k : ℕ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {D : Finset ι} {φ : ℕ → ι → ℝ} {ζ δ : ℝ}
  (P : Plan q φ K m h R ζ D δ k) (i : Families K) (u : Rows m)

/-- Each width is on the chosen mesh without any further rounding. -/
theorem ticks :
    ∃ t : P.Ticket i u → Fin (4 * h i.1+1),
      ∀ j, ((t j).val:ℝ) * ζ = P.size i u j ∧ 0 < (t j).val := by
  have B := P.deck.bands _ i.1.isLt
  have hw := P.valid i u
  rw [← B.stop i.2 u] at hw
  exact strip_ticks (B.slice i.2 u) hw

def tickWidth : P.Ticket i u → Fin (4*h i.1+1) := (P.ticks i u).choose

theorem tickWidth_eq (j : P.Ticket i u) : ((P.tickWidth i u j).val:ℝ) * ζ = P.size i u j :=
  ((P.ticks i u).choose_spec j).1

variable [Fintype ι] [DecidableEq ι] (proj : Finset ι → Q)

def billForm := totalForm
  (stripForm proj q (φ i.1) (P.strips i u) (P.tickWidth i u)) univ

def twiceForm (j : P.Ticket i u) :=
  mixed proj (leftMask q (φ i.1) (P.strips i u) j)
    (rightMask q (φ i.1) (P.strips i u) j) (8 * h i.1)

variable [Fintype Q] {H B : ℕ}

theorem billForm_mem (hh : 8 * h i.1 ≤ H) (hb : 4 * h i.1 ≤ B) :
    P.billForm i u proj ∈ profileStock Q H B := by
  apply total_mem
  apply profile_mem
  · intro j
    have := (P.tickWidth i u j).isLt
    omega
  · rw [Fintype.card_fin]
    exact (P.mesh_count i u).trans hb

theorem twiceForm_mem (hh : 8 * h i.1 ≤ H) (hb : 4 * h i.1 ≤ B)
    (j : P.Ticket i u) : P.twiceForm i u proj j ∈ profileStock Q H B := by
  apply mass_mem (f := weights proj (leftMask q (φ i.1) (P.strips i u))
    (rightMask q (φ i.1) (P.strips i u)) (fun _ => 8*h i.1))
  exact profile_mem _ _ _ _ (fun _ => hh) (by
    rw [Fintype.card_fin]
    exact (P.mesh_count i u).trans hb)

theorem billForm_eval (w : Q → ℝ) (off : ℝ) :
    (P.billForm i u proj).eval w =
      P.survey.bill (fun A => w (proj A)-off) i u / ζ := by
  rw [eq_div_iff (P.deck.bands _ i.1.isLt).tick.ne',billForm,eval_total]
  exact stripForm_eval proj q (φ i.1) (P.strips i u) (P.tickWidth i u)
    (P.tickWidth_eq i u) w off

theorem twiceForm_eval (w : Q → ℝ) (off : ℝ) (j : P.Ticket i u) :
    (P.twiceForm i u proj j).eval w =
      (2 * R i.1 * P.mass i u (fun A => w (proj A)-off) j) / ζ := by
  have hp := (P.deck.bands _ i.1.isLt).period
  rw [eq_div_iff (P.deck.bands _ i.1.isLt).tick.ne',twiceForm,mixed_eval _ _ _ _ _ off]
  change ((8*h i.1 : ℕ) : ℝ) * P.mass i u (fun A => w (proj A)-off) j * ζ = _
  rw [Nat.cast_mul,Nat.cast_ofNat, hp]
  ring

variable [DecidableEq Q] {l : List Q}

def addresses := readings proj (leftMask q (φ i.1) (P.strips i u))
  (rightMask q (φ i.1) (P.strips i u))

omit [Fintype Q] in
theorem addresses_card : (P.addresses i u proj).card ≤ 4 * (P.strips i u).length := by
  apply (readings_card _ _ _).trans
  rw [Fintype.card_fin]

omit [Fintype Q] in
theorem paid (hp : P.addresses i u proj ⊆ l.toFinset) (j : P.Ticket i u) (z : ℕ) :
    (mixed proj (leftMask q (φ i.1) (P.strips i u) j)
      (rightMask q (φ i.1) (P.strips i u) j) z).Supported l :=
  mixed_supported _ ((subset_biUnion_of_mem _ (mem_univ j)).trans hp) _

omit [Fintype Q] in
theorem billForm_paid (hp : P.addresses i u proj ⊆ l.toFinset) :
    (P.billForm i u proj).Supported l :=
  total_supported (f := stripForm proj q (φ i.1) (P.strips i u) (P.tickWidth i u))
    (fun j => P.paid i u proj hp j _) univ

omit [Fintype Q] in
theorem twiceForm_paid (hp : P.addresses i u proj ⊆ l.toFinset) (j : P.Ticket i u) :
    (P.twiceForm i u proj j).Supported l :=
  P.paid i u proj hp j _

end
end SFM.Sparse.Parity.Plan
