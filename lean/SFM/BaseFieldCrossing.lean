module

public import SFM.BaseFieldRunTiles
import Mathlib.Tactic.Positivity

/-!
# Charging a terminal crossing at its exact prefix

For each pair of runs, first bring the earlier right prefix across
the rest of the left list. Then bring the right run across the later
left suffix. These two rectangles and the target rectangle are
disjoint in the full crossing. Their total mass is at most the full
mass. There is no need to construct a parallel schedule.
-/

@[expose] public section
noncomputable section
namespace SFM.BaseField.Slots
open Finset Interleave PriceTransport

variable {α ι : Type*} [DecidableEq α] (A : ι → Finset α) {f : Finset α → ℝ}
    {B Z X : Type} [Fintype B] [DecidableEq B] [Fintype Z] [Nonempty Z]
    {N : ℕ} {a b u h : ℝ} {q : B → ℝ} {z : Z → B → ℝ} {F G : Finset B}
    {L R : List ι} {s : ι → B}

theorem three_rectangles (hf : IsSubmodular f) (P : Finset α)
    {U L Y V R W : Finset α} (hd : Disjoint (U ∪ (L ∪ Y)) (V ∪ (R ∪ W))) :
    mass f (P ∪ U) (L ∪ Y) V + mass f (P ∪ U ∪ V ∪ L) Y R +
      mass f (P ∪ U ∪ V) L R ≤ mass f P (U ∪ (L ∪ Y)) (V ∪ (R ∪ W)) := by
  obtain ⟨hu,hy⟩ := disjoint_union_left.mp hd
  have hw := (disjoint_union_right.mp (disjoint_union_right.mp hy).2).2
  rw [mass_union_left f P U, mass_union_right f (P ∪ U) _ V,
    mass_union_right f (P ∪ U ∪ V) _ R, mass_union_left f (P ∪ U ∪ V) L]
  linarith only [mass_nonneg hf P hu,mass_nonneg hf (P ∪ U ∪ V ∪ R) hw]

theorem swap_perm (pre post L R : List ι) :
    (pre ++ (L ++ R) ++ post).Perm (pre ++ (R ++ L) ++ post) :=
  (List.perm_append_comm.append_left pre).append_right post

omit [DecidableEq α] in
theorem nodup_cover (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) {l : List ι}
    (hn : l.Nodup) : l.Pairwise fun i j ↦ Disjoint (A i) (A j) :=
  List.Pairwise.imp (fun {i j} hij ↦ ha i j hij) hn

namespace Tracks
variable (t : Tracks N a b u q z) (hh : u ≤ h) (hq : ∀ i j, q i - q j ≤ 2*h)
include t hh hq

/-- An arbitrary exchange costs at most the full priority span times
the rectangle mass. -/
theorem swap_cost (s : ι → B) (hf : IsSubmodular f) (P : Finset α)
    (pre post : List ι) (hd : Disjoint (cover A L) (cover A R)) (F G : Finset B) :
    let W := scanWeighted A s f P N b u h q z F G
    W (pre ++ (R ++ L) ++ post) ≤ W (pre ++ (L ++ R) ++ post) +
      30 * mult Z * h * mass f (P ∪ cover A pre) (cover A L) (cover A R) := by
  dsimp only
  have he := scanWeighted_change A s f P (fun _ ↦ (swap_perm pre post L R).mem_iff)
    N b u h q z F G
  have hx := swap_price_bound A s hf P (priority N b u h q z F G) pre post hd
    (fun _ _ _ _ ↦ t.priority_gap hh hq F G _ _)
  rw [← he] at hx
  linarith only [(abs_le.mp hx).1]

/-- Widening the cap by the full mass pays for the new prefix and
the count penalty together. The surrounding original prefix is P. -/
theorem crossing_charge (s : ι → B) (hf : IsSubmodular f) (P : Finset α)
    (L₀ L₁ R₀ R₁ : List ι) (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hn : ((L₀ ++ (L ++ L₁)) ++ (R₀ ++ (R ++ R₁))).Nodup)
    (F G : Finset B) (i j : B) :
    let left := L₀ ++ (L ++ L₁)
    let right := R₀ ++ (R ++ R₁)
    let H := mass f P (cover A left) (cover A right)
    let Q := P ∪ cover A L₀ ∪ cover A R₀
    let c := mass f Q (cover A L) (cover A R)
    scanWeighted A s f Q N b u h q z F G (L ++ R) +
      u * (|(tally N b u q z i:ℝ)-tally N b u q z j| + 2) * c ≤
      scanWeighted A s f P N b u h q z F G (left ++ right) + 30 * mult Z * h * H := by
  have hdis := disjoint_cover A (List.pairwise_append.mp (nodup_cover A ha hn)).2.2
  simp only [cover_append] at hdis
  have h₁ := (disjoint_union_right.mp (disjoint_union_left.mp hdis).2).1
  have h₂ := (disjoint_union_right.mp (disjoint_union_left.mp
    (disjoint_union_right.mp (disjoint_union_left.mp hdis).2).2).2).1
  have h₃ := (disjoint_union_right.mp (disjoint_union_left.mp
    (disjoint_union_right.mp (disjoint_union_left.mp hdis).2).2).1).1
  have h₁' : Disjoint (cover A (L ++ L₁)) (cover A R₀) := by rwa [cover_append]
  have he₁ := t.swap_cost A hh hq s hf P L₀ (R ++ R₁) h₁' F G
  have he₂ := t.swap_cost A hh hq s hf P (L₀ ++ R₀ ++ L) R₁ h₂ F G
  have hp₁ := swap_perm L₀ (R ++ R₁) (L ++ L₁) R₀
  have hp₂ := swap_perm (L₀ ++ R₀ ++ L) R₁ L₁ R
  have hn' : (L₀ ++ R₀ ++ (L ++ R) ++ (L₁ ++ R₁)).Nodup := by
    simp only [List.append_assoc] at hp₁ hp₂ hn ⊢
    exact hp₂.nodup (hp₁.nodup hn)
  have hp := t.positive.le.trans hh
  have hw := scanWeighted_slice (N := N) (b := b) (q := q) (z := z) (F := F) (G := G)
    A s hf P (nodup_cover A ha hn') t.positive.le hp
  have hm := three_rectangles hf P hdis
  have hg : 0 ≤ mult Z := zero_le_one.trans (mult_ge Z)
  have hk : u * (|(tally N b u q z i:ℝ)-tally N b u q z j| + 2) ≤ 30 * mult Z * h := by
    linarith only [t.count_diameter hh hq i j, le_mul_of_one_le_left hp (mult_ge Z),hh,hp]
  have hc := mul_le_mul_of_nonneg_right hk (mass_nonneg hf (P ∪ cover A L₀ ∪ cover A R₀) h₃)
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 30 * mult Z * h by positivity)
  dsimp only
  simp only [cover_append,← union_assoc,List.append_assoc] at he₁ he₂ hw hm' ⊢
  linarith only [he₁,he₂,hw,hc,hm']

theorem merge_cap (s : ι → B) (hf : IsSubmodular f) (P : Finset α)
    (pre post : List ι) (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hn : (pre ++ (L ++ R) ++ post).Nodup)
    {i j : B} (hl : ∀ x ∈ L, sameKey N b u q z F G (s x) i)
    (hr : ∀ y ∈ R, sameKey N b u q z F G (s y) j)
    (ho : ∀ x ∈ L, ∀ y ∈ R, q (s y) ≤ q (s x))
    (hi : invertedPair N b u q z F G i j) :
    let Q := P ∪ cover A pre
    let c := mass f Q (cover A L) (cover A R)
    scanWeighted A s f Q N b u h q z F G (L ++ R) +
      u * (|(tally N b u q z i:ℝ)-tally N b u q z j| + 2) * c ≤
      (1 + 8 * mult Z) * scanWeighted A s f P N b u h q z F G (pre ++ (L ++ R) ++ post) := by
  have hp := nodup_cover A ha hn
  have hp' := nodup_cover A ha ((swap_perm pre post L R).nodup hn)
  have hd := disjoint_cover A (List.pairwise_append.mp (List.pairwise_append.mp
    (List.pairwise_append.mp hp).1).2.1).2.2
  have hc := (t.merge_charge A s hh hq hf P pre post hd hl hr ho hi).2.2.1
  have hu := t.positive.le
  have hw := scanWeighted_slice (N := N) (b := b) (q := q) (z := z) (F := F) (G := G)
    A s hf P hp hu (hu.trans hh)
  have hw' := scanWeighted_nonneg (N := N) (b := b) (q := q) (z := z) (F := F) (G := G)
    A s hf P hp' hu (hu.trans hh)
  dsimp only
  linarith only [hc,hw,mul_nonneg (zero_le_one.trans (mult_ge Z)) hw']

end Tracks

namespace RunTiles
variable [Fintype X] [DecidableEq X] (T : RunTiles L R s (signature N b u q z) X)
    {D : B → B → ℝ} {D' : X → X → ℝ} {C : ℝ} {i j : B}
    (t : Tracks N a b u q z) (hh : u ≤ h) (hq : ∀ i j, q i - q j ≤ 2*h)
    (hf : IsSubmodular f) (P : Finset α) (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hC : 1 ≤ C) (hD : ∀ i j, ∃ w, D i j ≤ C * |z w i - z w j|)
    (hd : ∀ i j, 0 ≤ D' i j) (hself : ∀ i, D' i i = 0)
    (hcost : ∀ i j, i ≠ j → D' i j ≤ D (T.rep i) (T.rep j) + 2 * C * u)
include t hh hq hf ha hC hD hd hself hcost

theorem merge_diameter (pre post : List ι) (hn : (pre ++ (L ++ R) ++ post).Nodup)
    (hl : ∀ x ∈ L, sameKey N b u q z F G (s x) i)
    (hr : ∀ y ∈ R, sameKey N b u q z F G (s y) j)
    (ho : ∀ x ∈ L, ∀ y ∈ R, q (s y) ≤ q (s x))
    (hi : invertedPair N b u q z F G i j) :
    PriceTransport.diameter D' (quotient A (P ∪ cover A pre) (L ++ R) T.r f) ≤
      pairFactor Z C * ((1 + 8 * mult Z) *
        scanWeighted A s f P N b u h q z F G (pre ++ (L ++ R) ++ post)) := by
  have hn' := (List.nodup_append.mp (List.nodup_append.mp hn).1).2.1
  exact (T.local_diameter A t (t.positive.le.trans hh) hf _ ha hn'
    (fun x hx ↦ (hl x hx).2) (fun y hy ↦ (hr y hy).2) F G hC hD hd hself hcost).trans
    (mul_le_mul_of_nonneg_left (t.merge_cap A hh hq s hf P pre post ha hn hl hr ho hi)
      (factor_nonneg hC))

theorem crossing_diameter (L₀ L₁ R₀ R₁ : List ι)
    (hn : ((L₀ ++ (L ++ L₁)) ++ (R₀ ++ (R ++ R₁))).Nodup)
    (hl : ∀ x ∈ L, tally N b u q z (s x) = tally N b u q z i)
    (hr : ∀ x ∈ R, tally N b u q z (s x) = tally N b u q z j) (F G : Finset B) :
    let left := L₀ ++ (L ++ L₁)
    let right := R₀ ++ (R ++ R₁)
    let H := mass f P (cover A left) (cover A right)
    let Q := P ∪ cover A L₀ ∪ cover A R₀
    PriceTransport.diameter D' (quotient A Q (L ++ R) T.r f) ≤
      pairFactor Z C * (scanWeighted A s f P N b u h q z F G (left ++ right) +
        30 * mult Z * h * H) := by
  have hn' : (L ++ R).Nodup := by
    obtain ⟨hL,hR,hd'⟩ := List.nodup_append.mp hn
    refine List.nodup_append.mpr ⟨(List.nodup_append.mp (List.nodup_append.mp hL).2.1).1,
      (List.nodup_append.mp (List.nodup_append.mp hR).2.1).1,?_⟩
    exact fun x hx y hy ↦ hd' x (by simp [hx]) y (by simp [hy])
  dsimp only
  exact (T.local_diameter A t (t.positive.le.trans hh) hf _ ha hn' hl hr F G hC hD hd hself
    hcost).trans (mul_le_mul_of_nonneg_left (t.crossing_charge A hh hq s hf P
      L₀ L₁ R₀ R₁ ha hn F G i j) (factor_nonneg hC))

end RunTiles
end SFM.BaseField.Slots
end

