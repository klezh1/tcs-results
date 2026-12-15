module

public import SFM.PriceTransportPosterior

/-!
# The exterior test for an ordinary posterior

A single number controls all eligible edges in each ordinary transcript.
We divide it by the likelihood of retention on that transcript. Multiplying
by the retained law in expectation restores the ordinary-law bound. Neither
a positive lower bound on that likelihood nor a public retention bit is
needed. This constructs the movement part of a signed-pair price test.
-/

@[expose] public section
namespace SFM.PriceTransport

open Finset Movement Resample SlabSlack
open scoped Classical
noncomputable section

variable {Ω I U T : Type*} [Fintype U] {ν : SlabSlack.Law Ω}
  {P : Signal ν I} {μ : Resample.Law U} {τ : U → T} {G : U → Prop}

namespace Coupling

variable (C : Coupling P μ τ G)

theorem likelihood_pos {a : P.State} (ha : 0 < P.joint.p a) :
    0 < likelihood μ τ G (C.map a) :=
  div_pos (C.posterior_pos ha) C.retained_positive

/-- The ordinary expectation may include contributions from observations
that are impossible on the retained event. Dropping those terms gives an
inequality in the required direction. -/
theorem avg_div_likelihood (K : U → ℝ)
    (hf : ∀ a b, τ a = τ b → K a = K b)
    (hk : ∀ a, 0 < μ.p a → 0 ≤ K a) :
    avg P.joint (fun a => K (C.map a) / likelihood μ τ G (C.map a)) ≤ avg μ K := by
  have ht : ∀ a b, τ a = τ b →
      K a / likelihood μ τ G a = K b / likelihood μ τ G b := by
    intro a b he
    rw [hf _ _ he, likelihood, likelihood, prob_fiber μ τ G he]
  rw [C.law (fun u => K u / likelihood μ τ G u), likelihood_identity μ τ G _ ht]
  refine avg_mono μ fun a ha => ?_
  rcases (likelihood_nonneg μ τ G a).eq_or_lt with he | hp
  · rw [← he, zero_mul]
    exact hk a ha
  · exact (mul_div_cancel₀ _ hp.ne').le

/-- Ordinary hidden bits extended to the balancing dummy. The price
pairing uses prior minus posterior, hence the sign below. -/
theorem post_center (X : I → U → Bool) (F W : Ω → I → ℝ)
    (hF : ∀ i a, 0 < P.joint.p a → F a.1 i = flag (fun u => X i u = true) (C.map a))
    (hW : ∀ o i, W o i = ν.mean (fun w => F w i) - F o i)
    {a : P.State} (ha : 0 < P.joint.p a) (i : I) :
    likelihood μ τ G (C.map a) * P.post W a i = -delta μ τ G (X i) (C.map a) := by
  have he : W = fun o i => ν.mean (fun w => F w i) - F o i :=
    funext fun o => funext (hW o)
  rw [he, P.post_centered (fun j => ν.mean (fun w => F w j)) F a ha i,
    C.mean_bit (X i) (fun w => F w i) (hF i)]
  change _ * (_ - posterior P.joint P.observed (fun b => F b.1 i) a) = _
  rw [C.post_bit (X i) (fun w => F w i) (hF i) ha, delta]
  ring

variable {ι L : Type*} [Fintype ι] [Fintype L] {Z : L → Type*} [∀ l, Fintype (Z l)]
  (X : ι → U → Bool) (R : Records U L Z) (A : Factors)
  {b n m r B : ℝ}

/-- Each direct edge or either dummy edge is certified by its actual
length and a pair in the ordinary records. -/
def Admissible (Y : I → U → Bool) (arc : I → I → ℝ → Prop) (b m : ℝ) : Prop :=
  ∀ i j d, arc i j d → ∃ x y, SameBitMotion (Y i) (X x) ∧ SameBitMotion (Y j) (X y) ∧
    Edge μ X R G A b m x y d

/-- Feed the edge estimates, under the *ordinary* law, into the retained
signal. The output H controls all pairs on the same sampled transcript. -/
theorem movement (hb : 0 < b) (hn : 0 < n) (hm : 0 < m)
    (hz : 1 / 2 ≤ prob μ.p G) (hr : 1 - prob μ.p G ≤ r)
    (hB : energy X R b n μ.p - avg μ (fun a => energy X R b n (kernel μ τ a)) ≤ B)
    (Y : I → U → Bool) (F W : Ω → I → ℝ)
    (hF : ∀ i a, 0 < P.joint.p a → F a.1 i = flag (fun u => Y i u = true) (C.map a))
    (hW : ∀ o i, W o i = ν.mean (fun w => F w i) - F o i)
    (arc : I → I → ℝ → Prop)
    (hedge : Admissible (μ := μ) (G := G) X R A Y arc b m)
    (hconn : ∀ i j, ∃ d, Path arc i j d) :
    ∃ H : P.State → ℝ,
      (∀ a, 0 < P.joint.p a → 0 ≤ H a) ∧
      (∀ a, 0 < P.joint.p a → ∀ i j, |P.post W a i - P.post W a j| ≤
        H a * distance arc i j) ∧
      avg P.joint H ≤ price A b n m B (2 * r) := by
  obtain ⟨K, hk, hf, hm'⟩ := common_motion μ τ X R G A hb hn hm hz hr hB
  refine ⟨fun a => K (C.map a) / likelihood μ τ G (C.map a), fun a ha =>
    div_nonneg (hm' _ (C.positive ha)).1 (C.likelihood_pos ha).le, ?_,
    (C.avg_div_likelihood K hf (fun a ha => (hm' a ha).1)).trans hk⟩
  intro a ha i j
  let u := C.map a
  let z := likelihood μ τ G u
  have hz' : 0 < z := C.likelihood_pos ha
  have hK := hm' u (C.positive ha)
  have he : ∀ i j d, arc i j d →
      |delta μ τ G (Y i) u - delta μ τ G (Y j) u| ≤ K u * d := by
    intro i j d hd
    obtain ⟨x, y, hx, hy, hxy⟩ := hedge i j d hd
    rw [same_delta μ τ G C.retained_positive hx u, same_delta μ τ G C.retained_positive hy u]
    exact hK.2 x y d hxy
  have hδ : |delta μ τ G (Y i) u - delta μ τ G (Y j) u| ≤ K u * distance arc i j := by
    rcases hK.1.eq_or_lt with hk | hk
    · obtain ⟨d, hd⟩ := hconn i j
      simpa only [← hk, zero_mul] using path_bound (fun t => delta μ τ G (Y t) u) he hd
    · rw [mul_comm, ← div_le_iff₀ hk]
      refine le_csInf (s := {d | Path arc i j d}) (hconn i j) (fun d hd => ?_)
      rw [div_le_iff₀ hk, mul_comm]
      exact path_bound (fun t => delta μ τ G (Y t) u) he hd
  change _ ≤ K u / z * _
  rw [div_mul_eq_mul_div, le_div_iff₀ hz', mul_comm, ← abs_of_pos hz', ← abs_mul, mul_sub]
  rw [C.post_center Y F W hF hW ha i, C.post_center Y F W hF hW ha j, neg_sub_neg, abs_sub_comm]
  exact hδ

end Coupling
end
end SFM.PriceTransport
