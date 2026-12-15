module

public import SFM.PriceTransportAdjustment
public import SFM.MeasuredSampleTimedMinor
public import SFM.MeasuredSampleTimedBuildsGrid

/-!
# Reading one signed correction on the original ground set

All cut masses are paid affine values, including the normalization
of the selected cut. The division by an oracle-dependent mass cancels
before producing any scalar. Thus the only fresh oracle calls are the
bisections within one selected grid.
-/

@[expose] public section
namespace SFM.PriceTransport.Adjustment
open Finset Slab SlabSlack MeasuredSample InternalPrice.PilotRoute FiniteMenu
open scoped Classical
noncomputable section

variable {α β ι J : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [DecidableEq ι] [Fintype ι] [Fintype J]
  (A : ι → Finset α) (φ : Finset α → Finset β) (r : J → Entry α ι)
  {h : History β} {d : ℕ}

structure Paid (A : ι → Finset α) (φ : Finset α → Finset β) (h : History β) (e : Entry α ι) :
    Prop where
  price : ∃ q : ℚ, (q:ℝ) = e.weight
  radius : ∃ q : ℚ, (q:ℝ) = e.radius
  volume : Measured h (fun f => e.cut.volume A (table φ f))

def raw (j : J) (z : Option (ι × ι)) (f : Table β) :=
  Pass.multiplier A (r j).cut.pre (r j).cut.parts (r j).cut.mask (table φ)
    (Pilot.sign (r j).cut.forward) f z / caps A φ r j f * tariff A φ r f

variable {A φ r} (hp : ∀ j, Paid A φ h (r j))

include hp

omit [Fintype α] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype J] in
theorem measured (j : J) : Measured h (caps A φ r j) := by
  obtain ⟨q,hq⟩ := (hp j).radius
  unfold caps
  rw [← hq]
  exact (hp j).volume.scale q

omit [Fintype α] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype J] in
theorem mass_paid (j : J) : Measured h (Mixture.weights (weights r) (caps A φ r) j) := by
  obtain ⟨q,hq⟩ := (hp j).price
  unfold Mixture.weights weights
  rw [← hq]
  exact (measured hp j).scale q

omit [Fintype α] [DecidableEq β] [Fintype ι] [DecidableEq ι] in
theorem tariff_paid : Measured h (tariff A φ r) :=
  Choice.measured_sum (S := univ) fun j _ => mass_paid hp j

omit [Fintype α] [Fintype ι] [DecidableEq β] in
theorem raw_paid (j : J) (z : Option (ι × ι)) : Measured h (raw A φ r j z) := by
  obtain ⟨c,hc⟩ := (hp j).radius
  obtain ⟨b,hb⟩ : ∃ b : ℚ, Pilot.sign (r j).cut.forward = (b : ℝ) :=
    ⟨if (r j).cut.forward then 1 else -1, by simp [Pilot.sign, apply_ite Rat.cast]⟩
  obtain ⟨d,hd⟩ : ∃ d : ℚ, Pass.keep (r j).cut.parts z = (d : ℝ) := by
    cases z with
    | none => exact ⟨0,by simp [Pass.keep]⟩
    | some z =>
      rw [Pass.keep]
      split
      · exact ⟨1,by simp⟩
      · exact ⟨0,by simp⟩
  have hm := measured hp j
  have hz : Public h (fun f => caps A φ r j f = 0) := by
    simpa only [le_antisymm_iff] using
      (hm.le (Measured.zero h)).map₂ ((Measured.zero h).le hm) And
  have he : raw A φ r j z = fun f => if caps A φ r j f = 0 then 0
      else ((b*d/c:ℚ) : ℝ) * tariff A φ r f := by
    funext f
    split
    · next hx => rw [raw,hx,div_zero,zero_mul]
    · next hx =>
      have hv : (r j).cut.volume A (table φ f) ≠ 0 :=
        fun he => hx (mul_eq_zero_of_right _ he)
      rw [raw,Pass.multiplier, caps,hb,hd,Rat.cast_div,Rat.cast_mul,hc]
      unfold Cut.volume at hv ⊢
      rw [mul_right_comm, mul_div_mul_right _ _ hv]
  rw [he]
  exact Measured.branch hz (Measured.zero h) ((tariff_paid hp).scale _)

def emit (A : ι → Finset α) (φ : Finset α → Finset β) (r : J → Entry α ι)
    (j : J) (z : Option (ι × ι)) : Goal β (Reading (Option ι)) :=
  fun f g => g ((Pass.l some none z,Pass.r some none z),raw A φ r j z f)

omit hp [Fintype α] [Fintype β] [DecidableEq β] in
theorem branch_eq (j : J) (f : Table β) (g : Reading (Option ι) → ℝ) :
    Mixture.branch (parts A φ r) (weights r) (caps A φ r) j f g =
      SampleGrid.Program.mean (table φ f) (fun z => emit A φ r j z f g)
        (Pass.program A (r j).cut.pre (r j).cut.parts (r j).cut.mask) := by
  let H (z : Option (ι × ι)) := PriceTransport.law (table φ f)
    (Pass.program A (r j).cut.pre (r j).cut.parts (r j).cut.mask) z * emit A φ r j z f g
  exact ((Fintype.equivFin (Option (ι × ι))).symm.sum_comp H).trans
    (PriceTransport.law_mean _ _ (fun z => emit A φ r j z f g))

variable (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hf : ∀ f, IsSubmodular f → IsSubmodular (table φ f))
    (hr : ∀ j, Legal (r j)) (ho : φ ∅ ∈ h) (hl : Fintype.card ι ≤ 2^d)

include ha hf hr ho hl

theorem one (j : J) :
    Timed h (8*d+4) (2*d) (reader β (Option ι))
      (Mixture.branch (parts A φ r) (weights r) (caps A φ r) j) := by
  let c := (r j).cut
  have hx : c.parts.flatten.length ≤ 2^d := (hr j).valid.length_le_card.trans hl
  have ht : SampleGrid.depth (Pass.front c.parts c.mask) (Pass.back c.parts c.mask) ≤ 2*d := by
    rw [SampleGrid.depth, two_mul]
    exact Nat.add_le_add (Nat.clog_le_of_le_pow ((List.length_filter_le _ _).trans hx))
      (Nat.clog_le_of_le_pow ((List.length_filter_le _ _).trans hx))
  have hu := (TimedBuilds.grid (h := []) A c.pre (Pass.disjoint A c.parts c.mask ha)).mono
    (show 4 * SampleGrid.depth (Pass.front c.parts c.mask) (Pass.back c.parts c.mask) + 4 ≤
      8*d+4 by omega) ht
  have hm : Mapped φ (some (φ ∅)) h [] := ⟨by simp,offset_paid ho⟩
  have he : localTable φ (some (φ ∅)) = table φ := by funext f U; simp [table]
  have hp' := hu.fixed_compiles.project_discrete hm (by rw [he]; exact hf)
  rw [he] at hp'
  refine (hp'.continue_fixed (k := emit A φ r j) (d := 0) (e := 0) ?_).congr ?_
  · exact fun _ he z => timed_pair ((raw_paid hp j z).mono he)
  · exact fun f _ g => (branch_eq j f g).symm

theorem timed :
    Timed h (8*d+4) (2*d+Fintype.card J) (reader β (Option ι)) (draw A φ r).payoff :=
  Mixture.timed _ _ _ _ _ (mass_paid hp)
    (fun _ hsub j => mul_nonneg (hr j).nn (cap_nonneg ha (hf _ hsub) hr j))
    (one hp ha hf hr ho hl)

end
end SFM.PriceTransport.Adjustment
