module

public import Sketch.Greedy
public import Sketch.Coins

/-!
The sum of the scores of the targets is the potential used to choose
the next branch of the greedy process. No value of a target set is
needed for this decision.
-/

@[expose] public section
namespace Sketch
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} (p : Params)

abbrev Weight (ι : Type) := Finset ι → ℚ

def Bounded (U : Family ι) (a : Vec ι) (w : Weight ι) : Prop :=
  ∀ S ∈ U, price a S ≤ p.T ∧ p.ScaleOK (price a S) (w S)

def credit (R : Finset ι) (a : Vec ι) (ℓ : Weight ι) (S : Finset ι) : ℚ :=
  2 * p.mass - R.card * p.step + p.K * price a S - ℓ S

def pot (R : Finset ι) (a : Vec ι) (ℓ w : Weight ι) (S : Finset ι) : ℚ :=
  w S * credit p R a ℓ S

def takeW (w : Weight ι) (i : ι) (u : ℚ) : Weight ι :=
  fun S => if i ∈ S then w S * (p.boost u / p.prob u) else w S

def skipW (w : Weight ι) (i : ι) (u : ℚ) : Weight ι :=
  fun S => if i ∈ S then w S * ((1 - p.boost u) / (1 - p.prob u)) else w S

def paidYes (ℓ : Weight ι) (u : ℚ) : Weight ι := fun S => ℓ S + u

def paidNo (ℓ : Weight ι) (i : ι) (u : ℚ) : Weight ι :=
  fun S => ℓ S + if i ∈ S then u else 0

variable {p} {f : Fee ι} {R A : Finset ι} {a : Vec ι} {ℓ w : Weight ι}
    {U : Family ι} {i : ι} {u : ℚ}

theorem Bounded.take (h : Bounded p U a w) (hu : 0 ≤ u)
    {W : Family ι} (hw : W ⊆ U) (hm : ∀ S ∈ W, price (inc a i u) S ≤ p.T) :
    Bounded p W (inc a i u) (takeW p w i u) := by
  intro S hs
  refine ⟨hm S hs, ?_⟩
  have h₀ := (h S (hw hs)).2
  by_cases hi : i ∈ S
  · simpa [takeW, hi, price_inc] using p.scale_yes h₀ hu
  · simpa [takeW, hi, price_inc] using h₀

theorem Bounded.skip (h : Bounded p U a w)
    {W : Family ι} (hw : W ⊆ U) (i : ι) (u : ℚ) :
    Bounded p W a (skipW p w i u) := by
  intro S hs
  obtain ⟨h₀,h₁⟩ := h S (hw hs)
  refine ⟨h₀, ?_⟩
  by_cases hi : i ∈ S
  · simpa [skipW, hi] using p.scale_no h₁ u
  · simpa [skipW, hi] using h₁

theorem Bounded.cap (h : Bounded p U a w) (pr : Prefix f R A a ℓ U)
    (S : Finset ι) (hs : S ∈ U) : pot p R a ℓ w S ≤ p.cap := by
  obtain ⟨hx,hscale⟩ := h S hs
  have hc : credit p R a ℓ S ≤ 3 * p.mass := by
    unfold credit Params.mass
    linarith [mul_le_mul_of_nonneg_left hx p.Kpos.le, pr.paid S,
      mul_nonneg (Nat.cast_nonneg (α := ℚ) R.card) p.step_pos.le]
  unfold pot Params.cap
  rw [mul_comm (3 * p.mass)]
  exact (mul_le_mul_of_nonneg_left hc hscale.1).trans
    (mul_le_mul_of_nonneg_right (p.scale_le hscale hx) (by have := p.mass_pos; positivity))

theorem Bounded.terminal (h : Bounded p U a w) (pr : Prefix f ∅ A a ℓ U)
    (S : Finset ι) (hs : S ∈ U) (hpos : 0 < pot p ∅ a ℓ w S) :
    f.val S ≤ 4 * p.K * p.T := by
  obtain ⟨hx,hscale⟩ := h S hs
  have hc : 0 < credit p ∅ a ℓ S := by
    by_contra! hc
    exact (not_le.mpr hpos) (mul_nonpos_of_nonneg_of_nonpos hscale.1 hc)
  simp [credit, Params.mass] at hc
  have ha := pr.accounts S hs
  simp only [inter_empty, union_empty] at ha
  linarith [mul_le_mul_of_nonneg_left hx p.Kpos.le,
    mul_le_mul_of_nonneg_right p.hK p.hT.le]

theorem Bounded.update (h : Bounded p U a w) (hi : i ∈ R) (hu : 0 ≤ u)
    (ℓ : Weight ι) (S : Finset ι) (hs : S ∈ U) :
    pot p R a ℓ w S ≤
      p.prob u * pot p (R.erase i) (inc a i u) (paidYes ℓ u) (takeW p w i u) S +
      (1 - p.prob u) * pot p (R.erase i) a (paidNo ℓ i u) (skipW p w i u) S := by
  have hcard : (R.card : ℚ) = (R.erase i).card + (1 : ℚ) := by
    exact_mod_cast (card_erase_add_one hi).symm
  have hyes :
      credit p (R.erase i) (inc a i u) (paidYes ℓ u) S =
      credit p R a ℓ S + p.step + p.K * (if i ∈ S then u else 0) - u := by
    unfold credit paidYes
    rw [price_inc, hcard]
    ring
  have hno :
      credit p (R.erase i) a (paidNo ℓ i u) S =
      credit p R a ℓ S + p.step - (if i ∈ S then u else 0) := by
    unfold credit paidNo
    rw [hcard]
    ring
  unfold pot
  rw [hyes,hno]
  have hd := (h S hs).2.1
  by_cases hiS : i ∈ S
  · simpa [takeW, skipW, hiS] using p.average_in u (w S) (credit p R a ℓ S) hu hd
  · simpa [takeW, skipW, hiS] using p.average_out u (w S) (credit p R a ℓ S) hu hd

theorem Bounded.next (h : Bounded p U a w) (hi : i ∈ R) (hu : 0 ≤ u)
    (ℓ : Weight ι) {W : Family ι} (hw : W ⊆ U) :
    (∑ S ∈ W, pot p R a ℓ w S) ≤
      ∑ S ∈ W, pot p (R.erase i) (inc a i u) (paidYes ℓ u) (takeW p w i u) S
    ∨ (∑ S ∈ W, pot p R a ℓ w S) ≤
      ∑ S ∈ W, pot p (R.erase i) a (paidNo ℓ i u) (skipW p w i u) S := by
  have ha := sum_le_sum fun S hs => h.update hi hu ℓ S (hw hs)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at ha
  suffices hav : ∀ x y z : ℚ, x ≤ p.prob u * y + (1 - p.prob u) * z → x ≤ y ∨ x ≤ z from
    hav _ _ _ ha
  intro x y z hh
  by_cases hy : x ≤ y
  · exact .inl hy
  · right
    by_contra! hz
    linarith [mul_lt_mul_of_pos_left (lt_of_not_ge hy) (p.prob_pos u),
      mul_le_mul_of_nonneg_left hz.le (sub_nonneg.mpr (p.prob_le u))]

end
end Sketch
