module

public import SFM.MeasuredSamplePost
public import SFM.MeasuredSampleCorrection

/-!
# From a signed pair to a signed endpoint

Choose one side fairly and retain it with probability equal to the
absolute coefficient divided by the measured bound. Negate the right
side. A missing endpoint gives no mark. A kept mark has the common
magnitude twice the bound, including when branches have unequal
coefficients. The factor two pays for retaining just one endpoint.
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh

open Finset SignBase PriceTransport SampleGrid.Program
open scoped Classical
noncomputable section

variable {ι α : Type}

def toss (x : Option ι) (c B : ℝ) (g : Bucket.Mark ι → ℝ) : ℝ :=
  fraction |c| B * g (x.map (fun i => (i, decide (0 < c)))) +
    (1 - fraction |c| B) * g none

def endpoint (z : Reading (Option ι)) (B : ℝ) (g : Bucket.Mark ι → ℝ) : ℝ :=
  (toss z.1.1 z.2 B g + toss z.1.2 (-z.2) B g) / 2

def thin (D : PairDraw (Table α) (Option ι)) (B : Table α → ℝ) :
    Goal α (Bucket.Mark ι) := fun f g => D.payoff f (fun z => endpoint z (B f) g)

variable [Fintype α] [DecidableEq α] {h : History α} {c B : Table α → ℝ}

theorem toss_paid (x : Option ι) (hc : Measured h c) (hb : Measured h B) :
    Compiles h 0 (discrete α (Bucket.Mark ι)) (fun f g => toss x (c f) (B f) g) := by
  have hu : Public h (fun f => x.map (fun i => (i, decide (0 < c f)))) :=
    ((Measured.zero h).lt hc).map (fun t => x.map (fun i => (i, decide t)))
  exact Compiles.ratio hc.abs hb
    (Compiles.result (D := discrete α (Bucket.Mark ι)) hu (fun _ _ _ => trivial))
    (Compiles.fixed h 0 none)

theorem endpoint_paid (x y : Option ι) (hc : Measured h c) (hb : Measured h B) :
    Compiles h 0 (discrete α (Bucket.Mark ι))
      (fun f g => endpoint ((x,y), c f) (B f) g) := by
  apply (Compiles.ratio (Measured.nat h 1) (Measured.nat h 2)
    (toss_paid x hc hb) (toss_paid y hc.neg hb)).congr
  intro f _ g
  norm_num [fraction, endpoint, min_def, max_def]
  ring

theorem thin_paid {q : ℕ} {D : PairDraw (Table α) (Option ι)}
    (hp : Compiles h q (reader α (Option ι)) D.payoff) (hb : Measured h B) :
    Compiles h q (discrete α (Bucket.Mark ι)) (thin D B) := by
  apply hp.post (d := 0) (k := fun z f g => endpoint z (B f) g)
  intro l hl z hz
  exact endpoint_paid _ _ (Measured.form hz.2) (hb.mono hl)

variable [DecidableEq ι]

theorem toss_moment (x : Option ι) {c B : ℝ} (hc : |c| ≤ B) (i : ι) :
    toss x c B (Bucket.value (2*B) i) = if some i = x then 2*c else 0 := by
  cases x with
  | none => simp [toss, Bucket.value]
  | some j =>
    by_cases hi : j = i
    · subst j
      have hm := mass_mul_fraction (abs_nonneg c) hc
      by_cases ht : 0 < c
      · simp only [toss, Option.map_some, Bucket.value, ↓reduceIte,
          decide_eq_true ht, mul_zero, add_zero]
        rw [abs_of_pos ht] at hm ⊢
        linarith only [hm]
      · simp only [toss, Option.map_some, Bucket.value, ↓reduceIte,
          decide_eq_false ht, Bool.false_eq_true, mul_zero, add_zero]
        rw [abs_of_nonpos (le_of_not_gt ht)] at hm ⊢
        linarith only [hm]
    · simp [toss, Bucket.value, hi, Ne.symm hi]

omit [Fintype α] [DecidableEq α] in
theorem thin_mean (D : PairDraw (Table α) (Option ι)) (B : Table α → ℝ)
    (f : Table α) (hb : ∀ a, |D.coeff f a| ≤ B f) (i : ι) :
    thin D B f (Bucket.value (2 * B f) i) = D.mean f (some i) := by
  unfold thin PairDraw.payoff PairDraw.mean
  refine sum_congr rfl (fun a _ => congrArg (D.prob f a * ·) ?_)
  simp only [PairDraw.output, endpoint, toss_moment _ (hb a),
    toss_moment _ (show |-D.coeff f a| ≤ B f by simpa using hb a),
    PairDraw.value, Slab.signedPair]
  split_ifs <;> ring

variable [Fintype ι] {β δ : Type} [LinearOrder β] [LinearOrder δ]
    (r : ι → Option ι) (s : ι ↪ β) (t : ι ↪ δ)

def corrected : Goal ι (Bucket.Mark ι) :=
  thin (correction r s t id (fun _ _ => 0)) (charge r s)

theorem corrected_paid {l : History ι} (hl : reads r s ⊆ l) :
    Compiles l (8 * depth ι + 4) (discrete ι (Bucket.Mark ι)) (corrected r s t) :=
  thin_paid (correction_paid r s t hl _) (charge_measured r s hl)

theorem corrected_exact {f : Table ι} (hf : IsSubmodular f) (i : ι) :
    corrected r s t f (Bucket.value (2 * charge r s f) i) =
      Travel.group r (greedyOn s f univ) i - Travel.group r (greedyOn t f univ) i := by
  let ν : SlabSlack.Law (Table ι) := ⟨{f}, fun _ => 1, by simp, by simp⟩
  have hu : ∀ o ∈ ν.support, IsSubmodular (id o) := by simpa [ν]
  have ho : f ∈ ν.support := mem_singleton_self f
  rw [corrected, thin_mean _ _ _ (correction_bound r s t id hu _ f ho),
    correction_mean r s t id hu _ f ho]
  rfl

end
end SFM.MeasuredSample.Mesh
