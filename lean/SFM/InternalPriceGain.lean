module

public import SFM.InternalPriceTrace

/-!
# Exact equality with a physical plan's potential drop

The simulation reads every completed log field. After passing to the
alphabet of actual traces, the ordinary pre- and post-experiment
potentials therefore agree with those of the prospective plan.
-/

@[expose] public section
namespace SFM.InternalPrice.Recorded
open Finset Kernels Movement RelativeGain MeasuredSample MeasuredSample.Run
  PolicyTrace InformationCost Prior
open scoped Classical
noncomputable section

variable {Table Code Q A R Y K Ω I B σ : Type} {S : List Q → Type}
  [Fintype Ω] [Fintype B] [Fintype R]
  (P : Problem Table Code Q A R Y S) (x : Ω → Table)
  {h : List Q} {q b : ℕ} (p : Policy Q R K S h q b)
  (w : Ω → ℝ) (y : Y) (next : Physical.Continue Ω Q R B K σ S)
  {L U : Type} {Z : U → Type} [Fintype L] [Fintype U] [∀ j, Fintype (Z j)]
  (π : Resample.Law Ω) (X : L → Ω → Bool) (D : Records Ω U Z)

theorem physical_gain (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 < π.p i → 0 < w i) (c n : ℝ) :
    decrease (combine π (traces P x p)) Prod.snd (bits Prod.fst X) (pull Prod.fst D) c n =
      (Physical.stage P x p w y next).gain P x h π X D c n := by
  rw [trace_gain, Physical.stage, Plan.universal_gain]
  exact (MeasuredSample.Run.Executes.decrease P x (fun _ _ => True) p π
    (rule_executes (B := B) (fun _ : Frame Q R K S => y))
    ((steps_le p).trans (Nat.le_succ _)) [] w hw hp X D c n).symm

variable {ι γ η J : Type} [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]
  [Fintype η] [LinearOrder γ] [Fintype K]
  {M : Slab.Layout I ι η} {r : I ↪ γ} {t : Slab.Scale ι}
  {H : SlabSlack.Family M r t Ω J} {G : Ω → Prop} {label : I → L}
  {s : Budget.Scale} {n : ℕ}
  (S₀ : Source H s π G X label D n)
  {d : Draw H.ν I K}
  (hf : ∀ i ∈ H.ν.support, ∀ g : K → ℝ,
    (trial (withAnswer P (fun _ _ => True)) (x i) p).mean (fun t => g t.answer) =
      ∑ j, d.prob i j * g j)
  {E : Type*} (f : E → InformationCost.Plan Ω Q R Y B σ (List (Letter R B)) S)
  (cost : E → ℕ) (e : E) (c : ℝ)

theorem physical_experiment
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 < π.p i → 0 < w i)
    (he : f e = Physical.stage P x p w y next)
    (ha : (cost e : ℝ) ≤ Rates.allowance s)
    (hs : (transcript P x p d hf).Shows H.θ (Rates.priceGrid s S₀.size S₀.cap)) :
    Experiment S₀ (transcript P x p d hf).emission
      (InformationCost.Plan.tests P x f cost h π X D c s.n) c e := by
  refine ⟨(transcript P x p d hf).resolves H.θ hs, ha, ?_⟩
  rw [Transcript.gain]
  change _ ≤ (f e).gain P x h π X D c s.n
  rw [he]
  exact (physical_gain P x p w y next π X D hw hp c s.n).le

end
end SFM.InternalPrice.Recorded
