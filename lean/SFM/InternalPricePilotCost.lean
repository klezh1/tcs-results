module

public import SFM.InternalPricePilotWeights

/-!
# Every pilot path fits its original angular cap

Measure each actual swap at a uniform positive floor d. Each phase
costs at most d times the mass of the entire pilot cut. Reversing a
path preserves every four-corner mass. The two halves together are
covered by the original measured pilot cap.
-/

@[expose] public section
namespace SFM.InternalPrice.PilotRoute
open Finset Interleave PriceTransport
open scoped Classical
noncomputable section

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
  (A : ι → Finset α) (P : Finset α) (p : Pilot ι) (f : Finset α → ℝ)
  (d : ℝ) {u v : List ι}

def amount (k : Key α ι) := (site A k).amount f

omit [DecidableEq ι] in
theorem amount_eq (i j : ι) :
    amount A f (P,j,i) = if Legal A (P,j,i) then cell A f P i j else 0 := by
  by_cases h : Legal A (P,j,i)
  · simp only [amount, site, h, ↓reduceDIte, ↓reduceIte, Site.amount, cell]
    exact mass_comm _ _ _ _
  · simp [amount, site, h, Site.amount]

theorem phase_bound (m : ι → Bool) {ws : List (List ι)} (hu : ws.flatten.Nodup)
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hf : IsSubmodular f) :
    fee (amount A f) (phase A m P ws) ≤ Pass.volume A P ws m f := by
  rw [fee_phase _ _ _ _ hu, Pass.volume, ← grid_mass]
  refine grid_mono A P fun Q i hi j hj => ?_
  have hn := cell_nonneg A hf (Pass.disjoint A ws m ha) Q hi hj
  rw [Pass.within_eq, amount_eq]
  split_ifs <;> first | exact le_rfl | exact hn

omit [DecidableEq ι] in
theorem fee_reverse (l : List (Key α ι)) :
    fee (amount A f) (backwards l) = fee (amount A f) l := by
  rw [fee_back]
  exact congrArg (fun g => fee g l) (funext (amount_flip A f))

theorem stages_bound (hu : u.Nodup) (h : v.Perm u)
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hf : IsSubmodular f)
    (hd : 0 ≤ d) (hr : ∀ k < p.len, d ≤ p.radius k) (l : ℕ) (hl : l ≤ p.len) :
    fee (amount A f) (stages A P p v l) * d ≤
      ∑ k ∈ range l, p.radius k * Pass.volume A P [u] (p.mask k) f := by
  induction l with
  | zero => simp [stages, fee]
  | succ l ih =>
    rw [stages, fee_append, add_mul, sum_range_succ]
    refine add_le_add (ih (Nat.le_of_succ_le hl)) ?_
    have hb := phase_bound A P f (p.mask l)
      (Path.nodup p.mask v (h.nodup_iff.mpr hu) l) ha hf
    rw [Path.volume_eq p.mask u A P h l f] at hb
    rw [mul_comm (p.radius _)]
    exact mul_le_mul hb (hr l hl) hd (mass_nonneg hf _ (Pass.disjoint A _ _ ha))

theorem cost [Fintype α] [Fintype ι] (hu : u.Nodup) (h : u.Perm v)
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hf : IsSubmodular f)
    (hd : 0 ≤ d) (hr : ∀ k < p.len, d ≤ p.radius k) :
    routeCost (site A) f (fun _ => d) (path A P p u v) ≤ p.cap A P u f := by
  have h₁ := stages_bound A P p f d hu (List.Perm.refl u) ha hf hd hr p.len le_rfl
  have h₂ := stages_bound A P p f d hu h.symm ha hf hd hr p.len le_rfl
  change (∑ k, visits _ k * amount A f k * d) ≤ _
  rw [← sum_mul, ← fee_visits, path, fee_append, fee_reverse, add_mul, Pilot.cap, two_mul]
  exact add_le_add h₁ h₂

end
end SFM.InternalPrice.PilotRoute
