module
public import SFM.RelativeGainCandidate

/-!
# Including measured reports in the current node's tests

The budget and time checks are deterministic and hold before any
probe outcomes. A lottery can have a different physical policy for
every setting without enlarging the public draw alphabet.
-/

@[expose] public section
namespace SFM.RelativeGain.Candidate
open Finset Resample Movement InformationCost Prior LiveProgress PolicyTrace
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι σ B : Type} {S : List Q → Type}
    [Fintype ι] [Fintype R] [Fintype B] {P : Kernels.Problem Ω Code Q A R Y S}
    {x : ι → Ω} {s : Budget.Scale} {L : ℕ} {u : State ι Q σ}
    {I U E : Type*} {Z : U → Type*} [Fintype I] [Fintype U] [∀ j, Fintype (Z j)]
    (hu : u.positive) (X : I → ι → Bool) (W : Records ι U Z)
    {J D : Type} [Fintype D] {q b a : ℕ}
    (p : Kernels.Policy Q R J S u.paid q b) (y : Y)
    (valid : Code → J → Prop) (fallback : D) (g : Trace Q R J S → D)
    (K : ι → Law D)

include y fallback in
theorem report_tested
    (hf : ∀ i, 0 < u.weight i → ∀ v : D → ℝ,
      (trial (MeasuredSample.withAnswer P valid) (x i) p).mean (fun z => v (g z)) = avg (K i) v)
    (hc : q ≤ a) (ha : 1 ≤ a) (hb : (a : ℝ) ≤ s.n^2)
    (hl : q+b+1 ≤ L) {cap : ℝ} (hq : (a : ℝ) ≤ cap) :
    (tests P x B s L u hu X W).tested cap
      (decrease (combine (u.rows hu) K) Prod.snd (bits Prod.fst X) (pull Prod.fst W)
        (s.p (-960000)) s.n) := by
  have hp : ∀ i, 0 < (u.rows hu).p i → 0 < u.weight i := fun i => (u.support hu i).mp
  exact Physical.stage_tested P x p u.weight y (fun _ _ _ _ => ()) hu.1 valid fallback g
    (u.rows hu) K hp (fun i h => hf i (hp i h)) X W
    (Candidate.plan (P := P) (x := x) (B := B) (s := s) (L := L) (u := u))
    Candidate.charge (physical P x B s L u hu p y a hc ha hb hl) rfl
    (s.positive _) (zero_lt_one.trans_le s.one_le) hq

variable {A' : Type} (f : E → Kernels.Policy Q R J S u.paid q b)
    (next : E → Physical.Continue ι Q R B J A' S)

/-- Direct inclusion of an entire family with a uniform price. -/
theorem include_test (hc : q ≤ a) (ha : 1 ≤ a) (hb : (a : ℝ) ≤ s.n^2)
    (hl : q+b+1 ≤ L) {cap gain : ℝ}
    (ht : (Plan.tests P x (fun e => Physical.stage P x (f e) u.weight y (next e))
      (fun _ => a) u.paid (u.rows hu) X W (s.p (-960000)) s.n).tested cap gain) :
    (tests P x B s L u hu X W).tested cap gain :=
  Tests.tested_mono (fun e => physical P x B s L u hu (f e) y a hc ha hb hl)
    (fun _ => le_rfl) (fun _ => le_rfl) ht

end
end SFM.RelativeGain.Candidate
