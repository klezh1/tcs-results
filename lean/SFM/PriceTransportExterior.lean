module
public import SFM.PriceTransportMotion
public import SFM.PriceTransportChannel

/-!
# Representative-price readings

The oracle provides a signed pair with a cap measured in the input's own
units. Dividing the reading by the same positive scale as the target need
not make the reading constant on a transcript. The only precision condition
below concerns the normalized scalar coefficient on equal transcripts.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset Movement Resample SlabSlack Slab
open scoped Classical
noncomputable section

variable {Ω I U T : Type*} [Fintype U] {ν : SlabSlack.Law Ω}
  {P : Signal ν I} {μ : Resample.Law U} {τ : U → T} {G : U → Prop}
  {ι L : Type*} [Fintype ι] [Fintype L] {Z : L → Type*} [∀ l, Fintype (Z l)]

variable [Fintype I] [DecidableEq I]

/-- A signed pair on every full branch, before division by the history's scale. -/
structure PairDraw (Ω I : Type*) where
  n : ℕ
  prob : Ω → Fin n → ℝ
  record : Ω → Fin n → ℕ
  left : Ω → Fin n → I
  right : Ω → Fin n → I
  coeff : Ω → Fin n → ℝ

namespace PairDraw
variable (U₀ : PairDraw Ω I)

def value (o : Ω) (j : Fin U₀.n) := signedPair (U₀.left o j) (U₀.right o j) (U₀.coeff o j)
def mean (o : Ω) (i : I) := ∑ j, U₀.prob o j * U₀.value o j i

/-- We only require a valid probability law on the worlds in scope. -/
structure Valid (ν : SlabSlack.Law Ω) : Prop where
  nn : ∀ o ∈ ν.support, ∀ j, 0 ≤ U₀.prob o j
  norm : ∀ o ∈ ν.support, ∑ j, U₀.prob o j = 1

variable (h : U₀.Valid ν) (θ : Ω → ℝ)
def signal : Signal ν I where
  n := U₀.n
  prob := U₀.prob
  nonneg := h.nn
  total := h.norm
  record := U₀.record
  reading o j := signedPair (U₀.left o j) (U₀.right o j) (U₀.coeff o j / θ o)

omit [Fintype I] in
theorem moment (o : Ω) (i : I) :
    (U₀.signal h θ).moment o i = U₀.mean o i / θ o := by
  simp only [Signal.moment, signal, mean, value, sum_div]
  apply sum_congr rfl
  intro j _
  unfold signedPair
  split_ifs <;> ring

theorem accurate (y : Ω → I → ℝ) (M : Ω → ℝ) {e c : ℝ}
    (hθ : ∀ o ∈ ν.support, 0 < θ o) (he : 0 ≤ e)
    (hb : ∀ o ∈ ν.support, ∑ i, |y o i - U₀.mean o i| ≤ e * M o)
    (hc : ∀ o ∈ ν.support, M o ≤ c * θ o) :
    (U₀.signal h θ).Accurate (fun o i => y o i / θ o) (e * c) := by
  intro o ho
  simp only [U₀.moment h θ, ← sub_div, abs_div, abs_of_pos (hθ o ho), ← sum_div]
  rw [div_le_iff₀ (hθ o ho), mul_assoc]
  exact (hb o ho).trans (mul_le_mul_of_nonneg_left (hc o ho) he)

omit [Fintype I] in
theorem pair (D : I → I → ℝ) (M : Ω → ℝ) {c : ℝ}
    (hθ : ∀ o ∈ ν.support, 0 < θ o)
    (hm : ∀ o ∈ ν.support, ∀ j, |U₀.coeff o j| * D (U₀.left o j) (U₀.right o j) ≤ M o)
    (hc : ∀ o ∈ ν.support, M o ≤ c * θ o) :
    ∀ a : (U₀.signal h θ).State, ∃ x y z,
      (U₀.signal h θ).sample a = signedPair x y z ∧ |z| * D x y ≤ c := by
  rintro ⟨o, j⟩
  refine ⟨_, _, _, rfl, ?_⟩
  rw [abs_div, abs_of_pos (hθ _ o.property), div_mul_eq_mul_div, div_le_iff₀ (hθ _ o.property)]
  exact (hm _ o.property j).trans (hc _ o.property)

theorem precise {η : ℝ}
    (hp : ∀ a b : (U₀.signal h θ).State,
      0 < (U₀.signal h θ).joint.p a → 0 < (U₀.signal h θ).joint.p b →
      U₀.record a.1 a.2 = U₀.record b.1 b.2 →
      U₀.left a.1 a.2 = U₀.left b.1 b.2 ∧
      U₀.right a.1 a.2 = U₀.right b.1 b.2 ∧
      |U₀.coeff a.1 a.2 / θ a.1 - U₀.coeff b.1 b.2 / θ b.1| ≤ η) :
    (U₀.signal h θ).Precise (2 * η) := by
  intro a b ha hb hab
  obtain ⟨hl, hr, hc⟩ := hp a b ha hb hab
  let u := U₀.coeff a.1 a.2 / θ a.1
  let v := U₀.coeff b.1 b.2 / θ b.1
  let x := U₀.left b.1 b.2
  let y := U₀.right b.1 b.2
  have he : ∀ i, (U₀.signal h θ).sample a i - (U₀.signal h θ).sample b i =
      signedPair x y (u - v) i := by
    intro i
    change signedPair (U₀.left a.1 a.2) (U₀.right a.1 a.2) u i - signedPair x y v i = _
    rw [hl, hr]
    change signedPair x y u i - signedPair x y v i = _
    unfold signedPair
    split_ifs <;> ring
  simp only [he]
  exact (signedPair_norm _ _ _).trans (mul_le_mul_of_nonneg_left hc two_pos.le)

end PairDraw

theorem Coupling.exterior (C : Coupling P μ τ G)
    (X : ι → U → Bool) (R : Records U L Z) (A : Factors)
    {b n m r B : ℝ} (hb : 0 < b) (hn : 0 < n) (hm : 0 < m)
    (hz : 1 / 2 ≤ prob μ.p G) (hr : 1 - prob μ.p G ≤ r)
    (hB : energy X R b n μ.p - avg μ (fun a => energy X R b n (kernel μ τ a)) ≤ B)
    (Y : I → U → Bool) (F W : Ω → I → ℝ)
    (hF : ∀ i a, 0 < P.joint.p a → F a.1 i = flag (fun u => Y i u = true) (C.map a))
    (hW : ∀ o i, W o i = ν.mean (fun w => F w i) - F o i)
    (arc : I → I → ℝ → Prop)
    (hedge : Coupling.Admissible (μ := μ) (G := G) X R A Y arc b m)
    (hconn : ∀ i j, ∃ d, Path arc i j d)
    {D : I → I → ℝ} (hd : ∀ i j, distance arc i j ≤ D i j)
    {target : Ω → I → ℝ} {ε η c budget : ℝ} (hc : 0 ≤ c)
    (hbias : P.Accurate target ε) (hprec : P.Precise η)
    (hpair : ∀ a, 0 < P.joint.p a → ∃ x y z,
      P.sample a = signedPair x y z ∧ |z| * D x y ≤ c)
    (hsmall : ε + η + c * price A b n m B (2 * r) ≤ budget) :
    Nonempty (P.Exterior D target W budget) := by
  obtain ⟨K, hk, hmove, hmean⟩ := C.movement X R A hb hn hm hz hr hB Y F W hF hW arc hedge hconn
  exact ⟨⟨ε, η, c, _, K, hc, hbias, hprec, hpair, hk,
    fun a ha i j => (hmove a ha i j).trans (mul_le_mul_of_nonneg_left (hd i j) (hk a ha)),
    hmean, hsmall⟩⟩

end
end SFM.PriceTransport
