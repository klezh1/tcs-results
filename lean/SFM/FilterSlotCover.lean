module

public import SFM.FilterTimeline

/-!
# Exceptional slots of the actual sweep timeline

Each ordinal and ordered pair has a fixed public slot. Dyadic labels are
based on the ordinary birth law. Distinct activations are disjoint by
the growth of the cover, including simultaneous activations.
-/

@[expose] public section
namespace SFM.FilterSweep
open Finset Movement Resample Information Ticks Budget InformationCost FilterEpoch
open scoped Classical
noncomputable section

variable {L Ω T : Type*} [Fintype L] [Fintype Ω] {n N : ℕ} {H : History Ω T}
  {X : L → Ω → Bool} {lost : Ω → Prop}

/-- Conditions checked before processing the public visits. -/
structure Legal (D : Timeline H X n) (N : ℕ) (lost : Ω → Prop) : Prop where
  floor : ∀ e, 0 < born H.μ X e → 1 / (n : ℝ)^3 ≤ born H.μ X e
  regular : ∀ t < N, ∀ a, 0 < H.μ.p a → D.awake t a → ∀ e,
    9 / 10 * born H.μ X e ≤ prob (kernel H.μ (H.info t) a) (split X e)
  nested : ∀ a t j, t < j → j < N → D.awake t a → D.awake j a → D.keep j a → D.keep t a
  ended : ∀ t < N, ∀ a, D.awake t a → ¬D.keep t a → lost a

namespace Timeline

variable (D : Timeline H X n)

theorem fresh_matching (t : ℕ) (a : Ω) :
    Crossing.Matching (univ \ (D.frame t a).cover) (D.fresh t a) := by
  rw [fresh]
  split
  · exact (D.action t a).exceptions.matching
  · exact .nil _

theorem fresh_threshold (t : ℕ) (a : Ω) (e : L × L) (he : e ∈ D.fresh t a) :
    D.awake t a ∧ D.weight t a e.1 e.2 < born H.μ X e / 2 := by
  rw [fresh] at he
  split at he
  · exact ⟨by assumption, (D.action t a).exceptions.short e.1 e.2 he⟩
  · contradiction

theorem fresh_edge (t : ℕ) (a : Ω) (e : L × L) (he : e ∈ D.fresh t a) :
    e.1 ≠ e.2 ∧ 0 < born H.μ X e := by
  refine ⟨((D.fresh_matching t a).ends he).2.2, ?_⟩
  have hh := (D.fresh_threshold t a e he).2
  have hn : 0 ≤ D.weight t a e.1 e.2 := gap_nonneg _ _ _ (current H t a).nonneg
  linarith

theorem fresh_separate (a : Ω) (t j : ℕ) (e f : L × L)
    (he : e ∈ D.fresh t a) (hf : f ∈ D.fresh j a) (hne : t = j → e ≠ f) :
    Disjoint (ends e) (ends f) := by
  have earlier (t j : ℕ) (e f : L × L) (he : e ∈ D.fresh t a) (hf : f ∈ D.fresh j a)
      (hj : t < j) : Disjoint (ends e) (ends f) := by
    apply disjoint_left.mpr
    intro k h₁ h₂
    have hh : k ∈ (D.frame (t+1) a).cover := by
      rw [D.cover_next]
      exact mem_union_right _ (mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he, h₁⟩)
    have h := touched_subset (D.fresh_matching j a)
      (mem_biUnion.mpr ⟨f, List.mem_toFinset.mpr hf, h₂⟩)
    exact (mem_sdiff.mp h).2 (D.growing a hj hh)
  rcases lt_trichotomy t j with h | h | h
  · exact earlier t j e f he hf h
  · subst j
    exact separate (D.fresh_matching t a) e f he hf (hne rfl)
  · exact (earlier j t f e hf he h).symm

theorem cover_iff (t : ℕ) (a : Ω) (k : L) :
    k ∈ (D.frame t a).cover ↔ ∃ j, j < t ∧ ∃ e ∈ D.fresh j a, k ∈ ends e := by
  induction t with
  | zero => simp [frame, start]
  | succ t ih =>
    rw [D.cover_next, mem_union, ih, touched, mem_biUnion]
    simp only [List.mem_toFinset]
    constructor
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, Nat.lt_succ_of_lt hj, h⟩
      · exact ⟨t, Nat.lt_succ_self _, h⟩
    · rintro ⟨j, hj, h⟩
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hh
      · exact .inr h
      · exact .inl ⟨_, hh, h⟩

abbrev Mark (H : History Ω T) (X : L → Ω → Bool) (n N : ℕ) :=
  Fin N × {e : L × L // e.1 ≠ e.2 ∧ 1 / (n : ℝ)^3 ≤ born H.μ X e}

abbrev MarkId (H : History Ω T) (X : L → Ω → Bool) (n N : ℕ) :=
  Fin (Fintype.card (Mark H X n N))

def mark (i : MarkId H X n N) : Mark H X n N := (Fintype.equivFin _).symm i

def marks (N : ℕ) : Epoch.Selections Ω (MarkId H X n N) (ℕ × T) where
  view i := (launch H (mark i).1).view
  active i a := (mark i).2.val ∈ D.fresh (mark i).1.val a
  publicChoice i a b he := by rw [D.fresh_eq (show H.info (mark i).1.val a =
    H.info (mark i).1.val b from (Prod.mk.inj he).2)]

variable {D} (V : Legal D N lost)

def toCover (V : Legal D N lost) : Cover H.μ X (MarkId H X n N) (ℕ × T) lost where
  slot := D.marks N
  edge i := (mark i).2.val
  keep i := D.keep (mark i).1.val
  different i := (mark i).2.property.1
  fresh a _ i hi j hj hne := by
    apply D.fresh_separate a _ _ _ _ hi hj
    intro ht he
    apply hne
    apply (Fintype.equivFin (Mark H X n N)).symm.injective
    exact Prod.ext (Fin.ext ht) (Subtype.ext he)
  nested i a hi := V.ended _ (mark i).1.isLt _ (D.fresh_threshold _ _ _ hi).1
  ordinary i a ha hi := by
    change _ ≤ prob (kernel H.μ (launch H (mark i).1).view a) _
    rw [Stop.row]
    exact V.regular _ (mark i).1.isLt a ha (D.fresh_threshold _ _ _ hi).1 _
  exception i a ha hi := by
    have hh := (D.fresh_threshold _ _ _ hi).2.le
    rw [weight, g, current_p _ ha, gap_eq] at hh
    change prob (kernel H.μ (launch H (mark i).1).view a) _ ≤ _
    rw [Stop.row]
    simp only [SFM.FilterEpoch.split, and_comm] at hh ⊢
    exact hh

theorem mark_floor (i : MarkId H X n N) :
    1 / (n : ℝ)^3 ≤ born H.μ X ((toCover V).edge i) := (mark i).2.property.2

theorem vertices (a : Ω) : (toCover V).vertices a = (D.frame N a).cover := by
  ext k
  rw [Cover.vertices, mem_biUnion, D.cover_iff]
  constructor
  · rintro ⟨i, hi, hk⟩
    exact ⟨_, (mark i).1.isLt, _, (mem_filter.mp hi).2, hk⟩
  · rintro ⟨j, hj, e, he, hk⟩
    have hf := D.fresh_edge j a e he
    let m : Mark H X n N := (⟨j,hj⟩, ⟨e, hf.1, V.floor e hf.2⟩)
    let i := Fintype.equivFin _ m
    have hi : mark i = m := Equiv.symm_apply_apply _ _
    refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · change (mark i).2.val ∈ D.fresh (mark i).1.val a
      rwa [hi]
    · change k ∈ ends (mark i).2.val
      rwa [hi]

end Timeline

end
end SFM.FilterSweep
