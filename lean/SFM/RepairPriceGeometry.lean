module

public import SFM.RepairPaidCounts
public import SFM.LiveProgressScores

/-!
# Instantiation on the signed transport scores

All original plain and signed fields are normalized by the same
positive scale. The per-level store contains exact count prefixes of
actual signed masks in every tie and bin. At a later version the new
records require no additional calls outside a movement trace.
-/

@[expose] public section
namespace SFM.Repair.Phases.Scores

open Finset PriceTransport LiveProgress
open scoped Classical
noncomputable section

variable {α Z : Type*} {K : ℕ} {δ : ℝ} {p p' : α → ℕ} {z z' : Z → α → ℝ}
  {U : Finset α}

/-- The center in real units, before normalization. -/
def center (δ : ℝ) (p : α → ℕ) (i : α) := (p i : ℝ) * δ

def ordered (K : ℕ) (δ : ℝ) (p : α → ℕ) (z : Z → α → ℝ) :
    Scores α (Signs Z) where
  K := K
  pos := p
  plain t := (4:ℝ)⁻¹ * (t * δ) + 3/2
  signed j := Mesh.normalize 4 (3/2) (score z (center δ p) j)

theorem ordered_balanced (hK : 0 < K) (hδ : 0 ≤ δ)
    (hs : ∀ j i, -2 ≤ score z (center δ p) j i ∧ score z (center δ p) j i ≤ 2) :
    (ordered K δ p z).Balanced := by
  refine ⟨hK, ?_, ?_, fun _ => rfl, ?_⟩
  · intro i
    simp only [ordered]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (p i)) hδ]
  · intro j i
    simp only [ordered, Mesh.normalize, Pi.smul_apply, smul_eq_mul]
    constructor <;> linarith only [hs j i]
  · intro k i
    simp only [ordered, Mesh.normalize, Pi.smul_apply, smul_eq_mul, score, center,
      Pi.add_apply, Pi.sub_apply]
    ring

theorem ordered_stable (K : ℕ) (δ : ℝ)
    (hp : ∀ i ∉ U, p i = p' i) (hz : ∀ i ∉ U, ∀ k, z k i = z' k i) :
    Stable (ordered K δ p z) (ordered K δ p' z') U := by
  refine ⟨rfl, rfl, hp, ?_⟩
  rintro i hi (_ | ⟨b, k⟩)
  · simp only [ordered, Mesh.normalize, Pi.smul_apply, score, center, hp _ hi]
  cases b <;> simp only [ordered, Mesh.normalize, Pi.smul_apply, score, Pi.add_apply,
    Pi.sub_apply, center, hp _ hi, hz _ hi]

theorem ordered_plain (K : ℕ) (hδ : 0 ≤ δ) (p : α → ℕ) (z : Z → α → ℝ) (a : ℕ) :
    1 ≤ (ordered K δ p z).plain a := by
  simp only [ordered]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hδ]

theorem plain_lip {C : ℕ} (hδ : 0 ≤ δ) (hK : δ * K ≤ 4 * C)
    (p : α → ℕ) (z : Z → α → ℝ) (a b : ℕ) :
    |(ordered K δ p z).plain a - (ordered K δ p z).plain b| * K ≤
      (C : ℝ) * displacement a b := by
  simp only [ordered, add_sub_add_right_eq_sub, ← mul_sub, ← sub_mul,
    abs_mul, abs_of_nonneg hδ, abs_of_pos (by norm_num : (0:ℝ) < 4⁻¹)]
  have he : |(a : ℝ) - b| = displacement a b := by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)), displacement,
        max_eq_right h, min_eq_left h, Nat.cast_sub h]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)), displacement,
        max_eq_left h, min_eq_right h, Nat.cast_sub h]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg (α := ℝ) (displacement a b))]

variable [Fintype α] [Fintype Z]

theorem ordered_events (K : ℕ) (δ : ℝ) (p : α → ℕ) {T : ℕ}
    (D : Z → Finset α) (a b : Z → ℝ)
    (hz : ∀ j i, i ∉ D j → z j i = a j ∨ z j i = b j)
    (hd : ∀ j, (D j).card ≤ T) :
    let s := ordered K δ p z
    s.allEvents.card ≤ s.sites.card + Fintype.card (Signs Z) * (2 * s.sites.card + T) := by
  let E := fun j : Signs Z => j.elim ∅ (fun x => D x.2)
  let val := fun (c : Z → ℝ) (j : Signs Z) (t : ℕ) =>
    (4 : ℝ)⁻¹ * score (fun i _ => c i) (fun _ => (t : ℝ)*δ) j () + 3/2
  refine (ordered K δ p z).event_count E (val a) (val b) ?_ ?_
  · rintro (_ | ⟨e,k⟩) i hi
    · exact Or.inl rfl
    have hi' : i ∉ D k := hi
    cases e <;> rcases hz k i hi' with hx | hx <;>
      simp [ordered, Mesh.normalize, score, center, val, hx]
  · rintro (_ | ⟨e,k⟩)
    · exact Nat.zero_le _
    exact hd k

end
end SFM.Repair.Phases.Scores
