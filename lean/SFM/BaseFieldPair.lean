module

public import SFM.BaseFieldSignature
public import SFM.BaseFieldDiameter
import Mathlib.Tactic.Positivity

/-!
# Diameter of a run pair from its actual signed slots

On the tile quotient adjoin one mask for the first run. Use a feature
for each signed chain of mesh masks and one for that extra bit. Their
counts are precisely the features used to separate the tile metric.
The base need not be tight on the first run.
-/

@[expose] public section
namespace SFM.BaseField.Slots
open Finset Widths CountSort PriceTransport Competitor
open scoped Classical
noncomputable section

variable {α Z : Type} [Fintype α] [DecidableEq α] [Fintype Z]
  {N : ℕ} {a b u : ℝ} {q : α → ℝ} {z : Z → α → ℝ}

abbrev Addresses (Z : Type) (N : ℕ) := Option ((Z × Bool) × Fin N)

def extend (N : ℕ) (b u : ℝ) (q : α → ℝ) (z : Z → α → ℝ) (G : Finset α) :
    Addresses Z N → Finset α
  | none => G
  | some w => masks N b u q z w

def select (N : ℕ) : Option (Z × Bool) → Finset (Addresses Z N)
  | none => {none}
  | some v => univ.image (fun i : Fin N => some (v,i))

def bit (G : Finset α) (i : α) : Bool := decide (i ∈ G)

omit [Fintype Z] in
theorem feature_eq (N : ℕ) (b u : ℝ) (q : α → ℝ) (z : Z → α → ℝ)
    (G : Finset α) (i : α) (w : Option (Z × Bool)) :
    feature (extend N b u q z G) (select N w) i =
      (Tracks.pairFeature N b u q z (bit G) i w : ℝ) := by
  classical
  cases w with
  | none =>
    by_cases hi : i ∈ G <;> simp [feature, select, extend, bit, Tracks.pairFeature,hi]
  | some v =>
    rw [feature, select, sum_image (by intro i _ j _ h; simpa only [Option.some.injEq,
      Prod.mk.injEq, true_and] using h)]
    simp only [extend, Tracks.pairFeature, signature_eq]
    exact sum_boole (fun k : Fin N => i ∈ masks N b u q z (v,k)) univ

theorem extended_count (N : ℕ) (b u : ℝ) (q : α → ℝ) (z : Z → α → ℝ)
    (G : Finset α) (i : α) :
    count (extend N b u q z G) i = (if i ∈ G then 1 else 0) + count (masks N b u q z) i := by
  rw [count,card_filter,Fintype.sum_option, count,card_filter]
  rfl

variable {f : Finset α → ℝ} {y : α → ℝ}

theorem extended_energy (N : ℕ) (b u : ℝ) (q : α → ℝ) (z : Z → α → ℝ)
    (G : Finset α) (hy : IsBase f y) (he : f ∅ = 0) :
    energy (extend N b u q z G) f y ≤ energy (masks N b u q z) f y + cutWidth f G := by
  rw [energy, Fintype.sum_option, extend]
  have hs := sum_add_sum_compl G y
  rw [hy.2] at hs
  have hh : Widths.residual f y G ≤ cutWidth f G := by
    rw [Widths.residual, cutWidth, he]
    linarith only [hy.1 Gᶜ,hs]
  change Widths.residual f y G + energy (masks N b u q z) f y ≤ _
  linarith

theorem cut_nonneg (G : Finset α) (hy : IsBase f y) (he : f ∅ = 0) :
    0 ≤ cutWidth f G := by
  have hs := sum_add_sum_compl G y
  rw [hy.2] at hs
  rw [cutWidth,he]
  linarith only [hs,hy.1 G,hy.1 Gᶜ]

/-- Applying the transport comparison to the actual quotient. The metric
D is evaluated on representatives, while D' includes the two diameter
allowances for a pair of distinct tiles. -/
theorem diameter_pair (h : Tracks N a b u q z) (G : Finset α)
    (hf : IsSubmodular f) (he : f ∅ = 0) (hy : IsBase f y)
    {c d : ℝ} (hc : ∀ i, (count (masks N b u q z) i : ℝ) = if i ∈ G then c else d)
    (hinj : Function.Injective (fun i => (bit G i, signature N b u q z i)))
    {P : ℝ} (hP : 1 ≤ P) {D D' : α → α → ℝ}
    (hD : ∀ i j, ∃ w, D i j ≤ P * |z w i - z w j|)
    (hd : ∀ i j, 0 ≤ D' i j) (hself : ∀ i, D' i i = 0)
    (hcost : ∀ i j, i ≠ j → D' i j ≤ D i j + 2 * P * u) :
    PriceTransport.diameter D' f ≤
      128 * (4*P) * (Fintype.card (Option (Z × Bool)) : ℝ)^4 * u *
        (energy (masks N b u q z) f y + (|c-d| + 2) * cutWidth f G) := by
  classical
  have hp := zero_le_one.trans hP
  have hu := h.positive.le
  have hP' : 1 ≤ 4 * P := by linarith
  let M := extend N b u q z G
  have hc' (i : α) : (count M i : ℝ) = if i ∈ G then c+1 else d := by
    rw [extended_count, Nat.cast_add,hc]
    split <;> push_cast <;> ring
  have hdom (i j : α) : D' i j ≤ 4 * P * u *
      univ.sup' univ_nonempty (fun w => |feature M (select N w) i - feature M (select N w) j|) := by
    by_cases hij : i = j
    · subst j
      rw [hself]
      apply mul_nonneg (by positivity)
      exact (abs_nonneg _).trans (le_sup'
        (fun w => |feature M (select N w) i - feature M (select N w) i|) (mem_univ none))
    obtain ⟨v,hv⟩ := h.pair_distance hp hD (bit G) i j (fun e => hij (hinj e))
    apply (hcost i j hij).trans
    apply hv.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← feature_eq, ← feature_eq]
    exact le_sup' (fun w => |feature M (select N w) i - feature M (select N w) j|) (mem_univ v)
  apply le_trans (pair_diameter M hf he hy G hc' (select N) hu hP' hd hdom)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hcount : |c+1-d| ≤ |c-d|+1 := by
    rw [show c+1-d = c-d+1 by ring]
    simpa using abs_add_le (c-d) 1
  have hm : energy M f y ≤ energy (masks N b u q z) f y + cutWidth f G :=
    extended_energy N b u q z G hy he
  linarith only [hm, mul_le_mul_of_nonneg_right hcount (cut_nonneg G hy he)]

end
end SFM.BaseField.Slots
