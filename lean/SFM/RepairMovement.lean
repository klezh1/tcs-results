module

public import SFM.RepairSlotRepair

/-!
# A single lattice movement charge for all price records at a phase

The slot width can be smaller than the position lattice by a fixed
factor. Rounding down still costs at most one integer step for each
allowed unit of shift. Both the old and the new bin are included.
-/

@[expose] public section
namespace SFM.Repair.Phases.Scores

open Finset
open scoped Classical
noncomputable section

variable {α ι : Type*} [Fintype α] [Fintype ι] {Q : Type} [DecidableEq Q]
  {s t : Scores α ι} {Z : Finset α} {K D C P : ℕ} {x y θ : ℝ}

private theorem floor_shift (hy : 1 ≤ y) (hθ : θ ≤ 1) (hd : (x-y)*K ≤ D) :
    ⌊(x-θ)*K⌋₊ ≤ ⌊(y-θ)*K⌋₊ + D := by
  rw [← Nat.floor_add_natCast (mul_nonneg (sub_nonneg.mpr (hθ.trans hy))
    (Nat.cast_nonneg _))]
  exact Nat.floor_mono (by linarith only [hd] :
    (x-θ)*K ≤ (y-θ)*K + D)

theorem raw_displacement (hx : 1 ≤ x) (hy : 1 ≤ y) (hθ : θ ≤ 1)
    (hd : |x-y| * K ≤ D) (B : ℕ) :
    displacement (⌊(x-θ)*K⌋₊ + B) (⌊(y-θ)*K⌋₊ + B) ≤ D := by
  have h₁ := floor_shift hy hθ
    ((mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg K)).trans hd)
  rw [abs_sub_comm] at hd
  have h₂ := floor_shift hx hθ
    ((mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg K)).trans hd)
  unfold displacement
  omega

theorem bin_distance (h : Stable s t Z) (hK : 0 < s.K)
    (hp : ∀ i, 1 ≤ s.plain i) (hl : 0 ≤ θ) (hu : θ ≤ 1) (i : α)
    (hd : |s.plain (s.pos i) - s.plain (t.pos i)| * s.K ≤ D) :
    displacement (s.location .bin (residue s.K θ) i) (t.location .bin (residue s.K θ) i) ≤ D := by
  have hs : s.location .bin (residue s.K θ) i =
      ⌊(s.plain (s.pos i)-θ)*s.K⌋₊ + ⌊θ*s.K⌋₊ :=
    s.read_slot_eq (s.plain_mem i) hK (hp _) hl hu
  have ht : t.location .bin (residue s.K θ) i =
      ⌊(s.plain (t.pos i)-θ)*s.K⌋₊ + ⌊θ*s.K⌋₊ := by
    rw [h.K, h.plain]
    exact t.read_slot_eq (t.plain_mem i) (h.K ▸ hK) (h.plain ▸ hp _) hl hu
  rw [hs, ht]
  exact raw_displacement (hp _) (hp _) hu hd _

theorem phase_repair (h : Stable s t Z) (hK : 0 < s.K)
    (hp : ∀ i, 1 ≤ s.plain i) (hl : 0 ≤ θ) (hu : θ ≤ 1)
    (hc : ∀ a b, |s.plain a - s.plain b| * s.K ≤ (C : ℝ) * displacement a b)
    (hd : ∀ i ∈ Z, displacement (s.pos i) (t.pos i) ≤ D)
    (tie bin : Reader α ι Q) {history : List Q} (hs : s.cache tie bin ⊆ history.toFinset)
    (ht : ∀ b ∈ t.occupied .tie (residue s.K θ),
      (tie b (t.entry .tie b (t.state (residue s.K θ)))).card ≤ P)
    (hb : ∀ b ∈ t.occupied .bin (residue s.K θ),
      (bin b (t.entry .bin b (t.state (residue s.K θ)))).card ≤ P) :
    (fresh history (t.atPhase .tie tie (residue s.K θ) ∪
      t.atPhase .bin bin (residue s.K θ))).length ≤
        Z.card * (D+1) * ((C+2)*P) := by
  have hpaid := union_subset_iff.mp hs
  have h₁ := repair h .tie tie (residue s.K θ) (D := D) hd ht hpaid.1
  have h₂ := repair h .bin bin (residue s.K θ) (D := C*D) (fun i hi =>
    bin_distance h hK hp hl hu i ((hc _ _).trans (by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hd i hi)) (Nat.cast_nonneg _))))
    hb hpaid.2
  refine (fresh_union _ _ _).trans ((Nat.add_le_add h₁ h₂).trans ?_)
  have h3 : (D + 1) + (C*D + 1) ≤ (D + 1) * (C+2) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm D C, Nat.one_mul]
    omega
  rw [← Nat.add_mul, ← Nat.mul_add, ← Nat.mul_assoc _ (C+2), Nat.mul_assoc Z.card (D+1) (C+2)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)

end
end SFM.Repair.Phases.Scores
