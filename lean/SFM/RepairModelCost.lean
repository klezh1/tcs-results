module

public import SFM.RepairModel
public import SFM.RepairBinCatalogue

/-!
# One common charge for all phase data

The installation pays once per distinct position and signed-score
event per mesh. Later lookups pay for changed binary records, count
prefixes and recalibrations. The exterior two bins are included in
the per-trial charge. There is no multiplication by the total number
of phases of the original sweep.
-/

@[expose] public section
namespace SFM.PriceTransport.Model

open Finset MeasuredSample Repair Repair.Phases Repair.Phases.Scores
open scoped Classical
noncomputable section

variable {α β γ ι κ Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [DecidableEq κ] [LinearOrder γ]
    {A : Model α β γ ι Z} {B : Model α β γ κ Z}
    {n N T D C G : ℕ} {h : History β} {U : Finset α} {θ : ℝ}

/-- An installation is described by plateaus with at most T exceptions
per field, independently of the phase or level. -/
def Plateaus (A : Model α β γ ι Z) (T : ℕ) : Prop :=
  ∃ (E : Z → Finset α) (a b : Z → ℝ),
    (∀ j i, i ∉ E j → A.birth j i = a j ∨ A.birth j i = b j) ∧
      ∀ j, (E j).card ≤ T

def events (Z : Type) [Fintype Z] (Q T : ℕ) :=
  2 * Q + Fintype.card (Signs Z) * (2 * Q + T)

def rate (α Z : Type) [Fintype α] [Fintype Z] (G : ℕ) :=
  3 * readerBudget Z + Tie.cost α + 2 * G

def namesCharge (A : Model α β γ ι Z) (N G : ℕ) :=
  ∑ n ∈ range (N+1), (Bins.catalogue (A.before n)).card * G

theorem install_level (ha : A.Plateaus T) (n G : ℕ) :
    (A.installed n).card + (Bins.catalogue (A.before n)).card * G ≤
      events Z (univ.image A.old).card T * rate α Z G := by
  obtain ⟨E,a,b,h₁,h₂⟩ := ha
  have he := ordered_events (2^n) A.step A.old E a b h₁ h₂
  have hc := stored_cost (A.old_balanced n) A.proj he
  have ht := Tie.initial (A.before n) A.priority A.resolve A.proj he
  have hb := Bins.initial (A.before n) he
  refine (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hc ht))
    (Nat.mul_le_mul_right _ hb)).trans_eq ?_
  simp only [levelBound, events, rate, sites, Model.before, ordered]
  ring

theorem install_cost (ha : A.Plateaus T) (N G : ℕ) :
    (A.initialBook N).card + A.namesCharge N G ≤
      (N+1) * (events Z (univ.image A.old).card T * rate α Z G) := by
  refine (Nat.add_le_add_right card_biUnion_le _).trans ?_
  rw [namesCharge, ← sum_add_distrib]
  simpa only [card_range,nsmul_eq_mul,Nat.cast_id] using
    sum_le_card_nsmul (range (N+1))
      (fun n => (A.installed n).card + (Bins.catalogue (A.before n)).card * G)
      _ (fun n _ => install_level ha n G)

/-- Two visits with the same birth alphabet and distinct quotient
alphabets. This records public movement alone. -/
structure Changes (B : Model α β γ κ Z) (A : Model α β γ ι Z)
    (U : Finset α) (D : ℕ) : Prop where
  priority : B.priority = A.priority
  proj : B.proj = A.proj
  step : B.step = A.step
  top : B.top = A.top
  radius : B.radius = A.radius
  pos : ∀ a ∉ U, B.old a = A.old a
  field : ∀ a ∉ U, ∀ k, B.birth k a = A.birth k a
  key : ∀ a ∉ U, B.resolve a = A.resolve a
  moved : ∀ a ∈ U, displacement (B.old a) (A.old a) ≤ D

theorem Changes.stable (hm : B.Changes A U D) (n : ℕ) :
    Stable (B.before n) (A.before n) U := by
  rw [before,before,hm.step]
  exact ordered_stable _ _ hm.pos hm.field

def traces (B : Model α β γ κ Z) (A : Model α β γ ι Z)
    (U : Finset α) (n : ℕ) (θ : ℝ) :=
  Bins.dirty (B.before n) (A.before n) U A.top θ

def motionCount (m D C : ℕ) := m * (D+1) * (C+2) + 2

theorem Changes.traces (hm : B.Changes A U D) (hl : 0 ≤ θ) (hu : θ ≤ 1)
    (hc : A.step * (2^n : ℕ) ≤ 4 * C) :
    (B.traces A U n θ).card ≤ U.card * (C * D + 1) + 2 := by
  refine Bins.changed (hm.stable n) (B.old_balanced n).positive
    (ordered_plain (2^n) B.pos.le B.old B.birth) hl hu ?_ hm.moved A.top
  rw [← hm.step] at hc
  exact plain_lip B.pos.le hc B.old B.birth

theorem Changes.lookup (hm : B.Changes A U D) (hl : 0 ≤ θ) (hu : θ ≤ 1)
    (hc : A.step * (2^n : ℕ) ≤ 4 * C) (hp : B.installed n ⊆ h.toFinset) :
    (fresh h (A.required n θ)).length ≤ U.card * (D+1) * ((C+2) * readerBudget Z) +
      2 * readerBudget Z + U.card * (D+1) * Tie.cost α := by
  obtain ⟨h₁,h₂⟩ := union_subset_iff.mp hp
  rw [hm.proj] at h₁
  rw [hm.proj,hm.priority] at h₂
  have he := hm.stable n
  have hc' : B.step * (2^n : ℕ) ≤ 4 * C := hm.step.symm ▸ hc
  have hu' := repaired_cost he (A.old_balanced n) A.proj
    (ordered_plain (2^n) B.pos.le B.old B.birth) hl hu
    (plain_lip B.pos.le hc' B.old B.birth) hm.moved h₁
  have ht := Tie.refresh he hm.key hm.moved h₂ θ
  exact (fresh_union _ _ _).trans (Nat.add_le_add
    ((fresh_union _ _ _).trans (Nat.add_le_add hu'
      ((fresh_card _ _).trans (fringe_cost (A.balanced n) _ _ _)))) ht)

theorem Changes.level (hm : B.Changes A U D) (hl : 0 ≤ θ) (hu : θ ≤ 1)
    (hc : A.step * (2^n : ℕ) ≤ 4 * C) (hp : B.installed n ⊆ h.toFinset) (G : ℕ) :
    (fresh h (A.required n θ)).length + (B.traces A U n θ).card * G ≤
      motionCount U.card D C * rate α Z G := by
  refine (Nat.add_le_add (hm.lookup hl hu hc hp)
    (Nat.mul_le_mul_right G (hm.traces hl hu hc))).trans ?_
  unfold motionCount rate
  ring_nf
  omega

end
end SFM.PriceTransport.Model
