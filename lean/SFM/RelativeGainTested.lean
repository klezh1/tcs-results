module
public import SFM.RelativeGainOffer

/-!
# Gain of a physical policy's finite report

Any ordinary report kernel agreeing with the trace law on positive rows
can be substituted into the coarser test. This covers zero-posterior
rows with arbitrary fallback behavior and arbitrary report functions of
the complete physical trace.
-/

@[expose] public section
namespace SFM.RelativeGain
open Finset Resample Movement InformationCost Prior MeasuredSample MeasuredSample.Run
open PolicyTrace LiveProgress
open scoped Classical
noncomputable section

private theorem law_eq {V : Type} [Fintype V] {p q : Law V} (h : ∀ v, p.p v = q.p v) : p = q := by
  cases p
  cases q
  simp only [Resample.Law.mk.injEq]
  exact funext h

theorem combine_eq {ι D : Type} [Fintype ι] [Fintype D] (μ : Law ι) {K J : ι → Law D}
    (h : ∀ i, 0 < μ.p i → K i = J i) : combine μ K = combine μ J := by
  apply law_eq
  rintro ⟨i,d⟩
  change μ.p i * (K i).p d = μ.p i * (J i).p d
  rcases (μ.nonneg i).eq_or_lt with he | he
  · rw [← he, zero_mul, zero_mul]
  · rw [h i he]

namespace Physical

variable {Ω Code Q A R Y Z ι B σ D : Type} {S : List Q → Type}
    [Fintype B] [Fintype R] [Fintype ι] [Fintype D]
    (P : Kernels.Problem Ω Code Q A R Y S)
    (x : ι → Ω) {h : List Q} {q b : ℕ} (p : Kernels.Policy Q R Z S h q b)
    (w : ι → ℝ) (y : Y) (next : Continue ι Q R B Z σ S)
    (hw : ∀ i, 0 ≤ w i)
    (valid : Code → Z → Prop) (fallback : D) (g : Trace Q R Z S → D)
    (μ : Law ι) (K : ι → Law D) (hpos : ∀ i, 0 < μ.p i → 0 < w i)
    (hf : ∀ i, 0 < μ.p i → ∀ v : D → ℝ,
      (trial (withAnswer P valid) (x i) p).mean (fun z => v (g z)) = avg (K i) v)

include hw hpos hf fallback

theorem stage_joint :
    reported μ ((stage P x p w y next).wordLaw P x h) (report P x p w y fallback g) =
      combine μ K := by
  apply combine_eq
  intro i hi
  apply imageLaw_ext
  intro v
  exact (stage_payoff P x p w y next hw valid (hpos i hi) fallback g v).trans (hf i hi v)

variable {L U E : Type*} {T : U → Type*} [Fintype L] [Fintype U] [∀ l, Fintype (T l)]
    (X : L → ι → Bool) (W : Records ι U T)
    (f : E → Plan ι Q R Y B σ (List (Letter R B)) S) (cost : E → ℕ)

theorem stage_tested (e : E) (he : f e = stage P x p w y next)
    {b₀ n a : ℝ} (hb : 0 < b₀) (hn : 0 < n) (ha : (cost e : ℝ) ≤ a) :
    (Plan.tests P x f cost h μ X W b₀ n).tested a
      (decrease (combine μ K) Prod.snd (bits Prod.fst X) (pull Prod.fst W) b₀ n) := by
  refine Tests.tested_single (T := Plan.tests P x f cost h μ X W b₀ n) e ha ?_
  change _ ≤ (f e).gain P x h μ X W b₀ n
  rw [he, ← stage_joint P x p w y next hw valid fallback g μ K hpos hf]
  exact Plan.report_le _ _ _ _ _ _ _ _ hb hn

end Physical
end
end SFM.RelativeGain
