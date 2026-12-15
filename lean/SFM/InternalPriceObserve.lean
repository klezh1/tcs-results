module

public import SFM.InternalPriceTrace
public import SFM.RestrictionAuditGrid
public import SFM.MeasuredSampleBuildsGrid

/-!
# Grid disclosure from the last signed reply

A terminal log determines all its paid signs, using the common launch
vector if there was no address query. Thus a grid on supported price
forms is sufficient for the full-trace resolution requirement.
-/

@[expose] public section
namespace SFM.InternalPrice.Recorded
open Finset Kernels FiniteMenu MeasuredSample MeasuredSample.Run PolicyTrace
open scoped Classical
noncomputable section

variable {Q K Ω I : Type} [Fintype Q] {F G : Finset (Form Q)} {h : List Q}
  {q b : ℕ} {legal : (Q → ℝ) → Prop}

theorem trace_observe (x : {a // legal a}) (p : Tree (menu G) K h q b) (u : Bits b) :
    let z := execute (experiment (menu G) legal (fun _ _ => True)) x p u
    refresh (menu G) (observe G x.val h) z.log = observe G x.val (addresses h z.log) := by
  induction p with
  | output _ => rfl
  | query i k ih => exact ih (observe G x.val (i :: _)) u
  | signal a k ih => exact ih (u 0) (Fin.tail u)

variable [Fintype Ω] [Fintype K]
  (x : Ω → {a // legal a}) (p : Tree (menu G) K h q b)
  {ν : SlabSlack.Law Ω} (d : Draw ν I K)
  (hf : ∀ o ∈ ν.support, ∀ g : K → ℝ,
    FiniteMenu.Simulation.payoff (menu G) (x o).val g p =
      ∑ j, d.prob o j * g j)

abbrev recorded :=
  transcript ((menu G).exactProblem legal) x p d
    (fun o ho g => (trial_payoff (menu G) legal (fun _ _ => True) (x o) p g).trans (hf o ho g))

abbrev LogPath := Actual ((menu G).exactProblem legal) x p

abbrev paid (w : LogPath x p) := addresses h w.val.log

omit [Fintype K] in
theorem last_reply {o : Ω} {w : LogPath x p}
    (hw : 0 < (traces ((menu G).exactProblem legal) x p o).p w) :
    refresh (menu G) (observe G (x o).val h) w.val.log = observe G (x o).val (paid x p w) := by
  obtain ⟨u, _, hu⟩ := positive _ _ _ hw
  subst w
  exact trace_observe _ p u

theorem shared_reply
    (hr : ∀ o ∈ ν.support, ∀ u ∈ ν.support, observe G (x o).val h = observe G (x u).val h)
    {o u : Ω} (ho : o ∈ ν.support) (hu : u ∈ ν.support)
    {w : LogPath x p} (hw : 0 < ((recorded x p d hf).law o).p w)
    (hv : 0 < ((recorded x p d hf).law u).p w) :
    observe G (x o).val (paid x p w) = observe G (x u).val (paid x p w) := by
  rw [← last_reply x p hw, ← last_reply x p hv, hr o ho u hu]

variable (θ : Ω → ℝ)

structure PaidForms (F : Finset (Form Q)) where
  numerator : LogPath x p → I → Form Q
  denominator : LogPath x p → Form Q
  supports : ∀ o ∈ ν.support, ∀ w, 0 < ((recorded x p d hf).law o).p w →
    denominator w ∈ F ∧ (denominator w).Supported (paid x p w) ∧
    (denominator w).eval (x o).val = θ o ∧
    ∀ i, numerator w i ∈ F ∧ (numerator w i).Supported (paid x p w) ∧
      (numerator w i).eval (x o).val = d.price o w.val.answer i

theorem paid_shows {n : ℕ} (s : Budget.Scale) (hn : s.n = n) {c : ℝ}
    (hc : c ≤ s.p 32001000)
    (hg : grid F (n ^ 10) (n ^ 202) ⊆ G)
    (hr : ∀ o ∈ ν.support, ∀ u ∈ ν.support, observe G (x o).val h = observe G (x u).val h)
    (a : PaidForms x p d hf θ F) :
    (recorded x p d hf).Shows θ (Rates.priceGrid s hn hc) := by
  refine (recorded x p d hf).shows_word θ s hn hc F G hg (fun o => (x o).val)
    (paid x p) (fun _ => a.numerator) (fun _ => a.denominator) a.supports ?_
  exact fun _ ho _ hu _ hw hv => ⟨shared_reply x p d hf hr ho hu hw hv, rfl, rfl⟩

end
end SFM.InternalPrice.Recorded
