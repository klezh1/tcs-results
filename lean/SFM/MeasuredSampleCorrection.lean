module

public import SFM.MeasuredSampleCoding

/-!
# Corrections inside ties and inside count groups

The same binary sampler can change between any two orders. Its output
is a signed pair of representatives. In a tie the cost is controlled
by the symmetric mask widths. In a count group it is controlled by
the one-sided residuals of the source greedy prices.
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh

open Finset SignBase CountSort Competitor PriceTransport
open scoped Classical
noncomputable section

variable {ι β δ κ Ω : Type} [Fintype ι] [DecidableEq ι]
    [LinearOrder β] [LinearOrder δ] [Fintype κ]
    (r : ι → Option ι) (s : ι ↪ β) (t : ι ↪ δ)

def correction (f : Ω → Table ι) (z : Ω → (binary r).Outcome → ℕ) :=
  (binary r).draw Bucket.atom ∅ (Bucket.ordered s univ) (Bucket.ordered t univ) r none f z

def reads := (binary r).reads Bucket.atom ∅ (Bucket.ordered s univ)

theorem reads_length : (reads r s).length = 4 * depth ι :=
  (binary r).reads_length _ _ _

theorem charge_measured {h : History ι} (hh : reads r s ⊆ h) :
    Measured h (charge r s) :=
  (binary r).cap_measured _ _ _ (rational r) hh

theorem charge_nonneg {f : Table ι} (hf : IsSubmodular f) : 0 ≤ charge r s f :=
  (binary r).cap_nonneg _ _ _ atoms hf

theorem correction_compile {h : History ι} (z : Table ι → (binary r).Outcome → ℕ) :
    Compiles h (8 * depth ι + 4 + 4 * depth ι) (reader ι (Option ι))
      (correction r s t id z).payoff :=
  (binary r).compile _ _ _ _ _ _ (rational r) atoms (order_perm s t) (order_length s) z

theorem correction_paid {h : History ι} (hh : reads r s ⊆ h)
    (z : Table ι → (binary r).Outcome → ℕ) :
    Compiles h (8 * depth ι + 4) (reader ι (Option ι))
      (correction r s t id z).payoff :=
  (binary r).paid _ _ _ _ _ _ (rational r) hh atoms (order_perm s t) (order_length s) z

section Joint

variable (f : Ω → Table ι) {ν : SlabSlack.Law Ω}
    (hf : ∀ o ∈ ν.support, IsSubmodular (f o)) (z : Ω → (binary r).Outcome → ℕ)

include hf in
theorem correction_valid : (correction r s t f z).Valid ν :=
  (binary r).valid _ _ _ _ _ _ f atoms hf z

include hf in
theorem correction_mean (o : Ω) (ho : o ∈ ν.support) (j : Option ι) :
    (correction r s t f z).mean o j =
      Travel.pushed r (greedyOn s (f o) univ) j - Travel.pushed r (greedyOn t (f o) univ) j := by
  rw [correction, PriceTransport.Pilot.mean _ _ _ _ _ _ _ f atoms hf _
    (Bucket.ordered_nodup _ _) (order_perm s t) (separates r _) _ ho,
    coordinate, coordinate]

include hf in
theorem correction_bound (o : Ω) (ho : o ∈ ν.support) (a : Fin (correction r s t f z).n) :
    |(correction r s t f z).coeff o a| ≤ charge r s (f o) := by
  have h := (binary r).bound Bucket.atom ∅ _ _ r none f atoms hf z (order_perm s t)
    (fun _ _ => 1) (fun _ _ _ _ _ => le_rfl) o ho a
  rwa [mul_one] at h

end Joint

variable (M : κ → Finset ι) {f : Table ι}

theorem tie_width (hr : Respects M r) (hf : IsSubmodular f) (he : f ∅ = 0) :
    Bucket.maxWidth (collapse r f) ≤
      4 * (∑ m, cutWidth f (M m)) * logFactor ι := by
  obtain ⟨A,hA⟩ := Bucket.maxWidth_attained (collapse r f)
  rw [← hA, collapse_width]
  refine signature_bound M hf he _ ?_
  exact fun i j hij => by rw [fiber_mem, fiber_mem, hr i j hij]

theorem tie_charge (hr : Respects M r) (hf : IsSubmodular f) (he : f ∅ = 0) :
    charge r s f ≤ 2 * (depth ι : ℝ) * (4 * (∑ m, cutWidth f (M m)) * logFactor ι) :=
  (charge_bound r s f).trans
    (mul_le_mul_of_nonneg_left (tie_width r M hr hf he) (by positivity))

theorem sector_charge (hr : Respects M r) (hf : IsSubmodular f) (he : f ∅ = 0) :
    (∑ c ∈ occupied (count M), charge r s (sector (count M) c f)) ≤
      ((occupied (count M)).card : ℝ) * (2 * (depth ι : ℝ) *
        (4 * energy M f (greedyOn s f univ) * logFactor ι)) := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun c hc => (charge_bound _ _ _).trans
    (mul_le_mul_of_nonneg_left (width_sector s c M hr hc hf he) (by positivity))

/-- After the correction, each active coordinate is the original price
in that count group, projected onto its recorded representative. -/
theorem sector_target {t : Option ι ↪ δ} (f : Table ι) (j : ι) :
    greedyOn t (active r f) univ (some j) +
      (Travel.group r (greedyOn s f univ) j -
       Travel.group r (greedyOn (gathered r t s) f univ) j) =
      Travel.group r (greedyOn s f univ) j := by
  rw [gathered_price r t s]
  ring

end
end SFM.MeasuredSample.Mesh
