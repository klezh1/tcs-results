module
public import SFM.RelativeGainMixture

/-!
# Replacing a full word by its reported field

A proposed test may have an arbitrary finite word alphabet and length.
The public report is a deterministic function of this word. Every
ordinary row, including a row erased by a previous check, uses its own
word distribution. Its probability of each report is obtained by summing
the likelihoods of all corresponding words.
-/

@[expose] public section
namespace SFM.RelativeGain
open Finset Movement Resample
open scoped Classical
noncomputable section

variable {Ω V D Y L U : Type*} [Fintype Ω] [Fintype V] [Fintype D] [Fintype Y]

/-- Push a law through a report map. The support may be a strict subset
of the declared report alphabet. -/
def imageLaw (q : Law D) (f : D → Y) : Law Y where
  p y := ∑ d with f d = y, q.p d
  nonneg y := sum_nonneg fun d _ => q.nonneg d
  total := by
    simp only [sum_filter]
    rw [sum_comm]
    simp [q.total]

theorem image_projects (q : Law D) (f : D → Y) : Projects (imageLaw q f) q f := by
  intro g
  simp only [avg, imageLaw, sum_mul, sum_filter]
  rw [sum_comm (s := univ (α := Y))]
  simp

theorem imageLaw_ext (p : Law Y) (q : Law D) (f : D → Y)
    (h : ∀ g : Y → ℝ, avg q (fun d => g (f d)) = avg p g) : imageLaw q f = p := by
  have he : (imageLaw q f).p = p.p := by
    funext y
    have e := (image_projects q f (fun z => if z = y then 1 else 0)).symm.trans
      (h (fun z => if z = y then 1 else 0))
    simpa only [avg, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] using e
  cases p
  unfold imageLaw at *
  simp only [Resample.Law.mk.injEq]
  exact he

variable (μ : Law Ω) (K : Ω → Law D) (report : D → Y)

/-- An ordinary row followed by the observed report. -/
def reported := combine μ (fun x => imageLaw (K x) report)

theorem reports_project :
    Projects (reported μ K report) (combine μ K) (fun z => (z.1, report z.2)) := by
  intro g
  rw [reported, combine_mean, combine_mean]
  have e := fun x => image_projects (K x) report (fun y => g (x, y))
  simp only [e]

variable [Fintype L] [Fintype U] {Z : U → Type*} [∀ l, Fintype (Z l)]
    (X : L → Ω → Bool) (R : Records Ω U Z)

theorem report_decrease {b n : ℝ} (hb : 0 < b) (hn : 0 < n) :
    decrease (reported μ K report) Prod.snd (bits Prod.fst X) (pull Prod.fst R) b n ≤
      decrease (combine μ K) Prod.snd (bits Prod.fst X) (pull Prod.fst R) b n := by
  have hp := reports_project μ K report
  rw [← hp.decrease_eq _ _ b n Prod.snd (fun z => report z.2) (fun _ _ _ _ => Iff.rfl)]
  exact decrease_le _ _ Prod.snd (fun _ _ e => congrArg report e) _ _ hb hn

end
end SFM.RelativeGain
