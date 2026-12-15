module

public import SFM.RepairBirthCost
public import SFM.CenterUpdateExpose
public import SFM.SparsePersistence

/-!
# Resetting the installed geometry of actual treated slabs

The public key preserves the birth partition, center, representative,
and any additional field data. Both old and new layouts always use
the original ground labels. Marks are monotone, but centers, partitions
and field values may otherwise change. There is no dependence on the
number of intervening resets.
-/

@[expose] public section
namespace SFM.Repair

open Finset Budget CenterUpdate Folds
open scoped Classical
noncomputable section

variable {α σ K ι : Type*} {s : Scale} {x c c' : α → ℝ} {w g R δ ζ o : ℝ}
  {Z Z' : Finset α} {rep rep' : α → α} {extra extra' : α → K} {idx : ℝ → ℕ}
  (B : Slabs σ x w g)

abbrev LabelKey (σ α K : Type*) := (Option σ × ℝ × α) × K

def angular (Z : Finset α) (R : ℝ) (c : α → ℝ) (rep : α → α)
    (idx : ℝ → ℕ) (extra : α → K) : Layout α (LabelKey σ α K) where
  pos i := idx (B.score Z R c i)
  key i := (B.key Z R c rep i, extra i)

variable [Fintype α] [Fintype σ]

omit [Fintype σ] in
/-- Site count uses only the number of angular values, independently
of the number of distinct extra fields and priority keys. -/
theorem angular_count (hδ : 0 < δ) (o : ℝ) (Z : Finset α) (R : ℝ)
    (c : α → ℝ) (rep : α → α) (idx : ℝ → ℕ) (extra : α → K) :
    (univ.image (angular B Z R c rep idx extra).pos).card =
      (univ.image (B.angle Z R c (tick o δ ∘ idx))).card := by
  have he : univ.image (B.angle Z R c (tick o δ ∘ idx)) =
      (univ.image (angular B Z R c rep idx extra).pos).image (tick o δ) := by
    rw [image_image]
    rfl
  rw [he, card_image_of_injective _ (tick_increasing o hδ).injective]

theorem angular_sites (hδ : 0 < δ) (o : ℝ)
    (h : Positions x Z (s.p (-31360000)) c)
    (hb : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hw : s.p (-31999681) ≤ w) (hw' : w ≤ s.p (-31360000))
    (hsmall : ∀ z, ((B.labels z).card : ℝ) ≤ s.p 32000)
    (hz : (Z.card : ℝ) ≤ s.p 2240000)
    (rep : α → α) (idx : ℝ → ℕ) (extra : α → K) :
    ((univ.image (angular B Z (s.p (-31360000)) c rep idx extra).pos).card : ℝ) ≤
      (univ.image (B.angle ∅ (s.p (-31360000)) x (tick o δ ∘ idx))).card + s.p 2944000 := by
  rw [angular_count B hδ o]
  have hn := Nat.cast_le (α := ℝ) |>.mpr (B.count_angles (s.nn _) h hb (tick o δ ∘ idx))
  rw [Nat.cast_add] at hn
  exact hn.trans (add_le_add_right (B.exposure_scaled s hw hw' hsmall hz) _)

theorem angular_motion (hδ : 0 < δ) (hstep : s.p (-32000384) ≤ 128 * δ)
    (hw : w ≤ s.p (-31360000)) (hZ : Z ⊆ Z')
    (h : Positions x Z (s.p (-31360000)) c) (h' : Positions x Z' (s.p (-31360000)) c')
    (hr : ∀ i ∉ Z, rep i = i) (hr' : ∀ i ∉ Z', rep' i = i)
    (hf : ∀ y, 0 ≤ y → y ≤ 1 → |tick o δ (idx y) - y| ≤ ζ) (hζ : ζ ≤ w)
    (he : ∀ i ∉ B.exposed Z' (s.p (-31360000)), extra i = extra' i)
    {H S A L : ℕ} :
    let D := B.exposed Z' (s.p (-31360000))
    ∃ a b, Program.Motion ⟨D.card, Z'.card, jumpCap s, H, S, L, A⟩
      (angular B Z (s.p (-31360000)) c rep idx extra)
      (angular B Z' (s.p (-31360000)) c' rep' idx extra') D Z' a b := by
  let round := tick o δ ∘ idx
  let R := s.p (-31360000)
  let q := B.angle Z R c round
  let q' := B.angle Z' R c' round
  have hf' : ∀ y, 0 ≤ y → y ≤ 1 → |round y - y| ≤ ζ := hf
  refine motion_of_keys q q' (fun _ => rfl) (fun _ => rfl) le_rfl le_rfl hδ
    (jump_interval hstep) x ?_ ?_ ?_
  · intro i hi
    have h₀ := B.outside hZ h h' hr hr' round hi
    exact ⟨h₀.1, Prod.ext h₀.2 (he _ hi)⟩
  · intro i hi
    exact B.changed hw hZ h h' hr hr' hf' hζ i (Or.inl hi)
  · intro i hi _
    exact B.exposed_near hw h hf' hζ hi

omit [Fintype σ] in
theorem persist_extra [Nonempty α] {l₀ l l' : α → α → ℝ} {b : ℝ}
    {d d' : α → ℝ} (v : ι → α → ℝ)
    (h : Sparse.Change l₀ l d b) (h' : Sparse.Change l₀ l' d' b)
    (hv : ∀ t i j, |v t i - v t j| ≤ l₀ i j / 8)
    (code : α → (ι → ℝ) → K) {i : α} (hi : d i = 0) (hi' : d' i = 0) :
    code i (fun t => Sparse.persist l (v t) d b i) =
      code i (fun t => Sparse.persist l' (v t) d' b i) := by
  apply congrArg (code i)
  funext t
  rw [Sparse.persist_fixed h (hv t) hi, Sparse.persist_fixed h' (hv t) hi']

end
end SFM.Repair
