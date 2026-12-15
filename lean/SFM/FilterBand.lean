module

public import SFM.FilterBirthVisit

/-!
# Charging additions to the exceptional set

A public slot includes the proposed pair of birth labels. Only slots
that add two still uncovered endpoints are active. The law need be
known on positive support only. Dyadic classification is fixed at birth
and the proof uses the entire realized matching in each band.
-/

@[expose] public section
namespace SFM.FilterEpoch
open Finset Movement Resample Information Ticks Budget InformationCost
open scoped Classical
noncomputable section

variable {Ω ι L T : Type*} [Fintype Ω] [Fintype ι] [Fintype L]
  (μ : Law Ω) (X : L → Ω → Bool)

def split (e : L × L) (x : Ω) := X e.1 x ≠ X e.2 x
def born (e : L × L) := prob μ.p (split X e)
def ends (e : L × L) := ({e.1, e.2} : Finset L)

omit [Fintype L] [Fintype ι] [Fintype Ω] in
/-- The matching may be chosen after seeing the cut. -/
theorem make_matching (a : Ω) (e : ι → L × L) (I : Finset ι)
    (hp : ∀ i ∈ I, (e i).1 ≠ (e i).2)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (ends (e i)) (ends (e j)))
    (V : Finset L) (hv : ∀ i ∈ I, ends (e i) ⊆ V) :
    ∃ M, Crossing.Matching V M ∧
      (∀ p ∈ M, ∃ i ∈ I, e i = p) ∧
      (Crossing.crossing (fun l => X l a) M : ℝ) = ∑ i ∈ I, flag (split X (e i)) a := by
  induction I using Finset.induction_on generalizing V with
  | empty => exact ⟨[], .nil _, by simp, by simp [Crossing.crossing, Crossing.edgeSum]⟩
  | @insert i S hi ih =>
    have hh (j) (hj : j ∈ S) : j ∈ insert i S := mem_insert_of_mem hj
    have hV : ∀ j ∈ S, ends (e j) ⊆ (V.erase (e i).1).erase (e i).2 := by
      intro j hj k hk
      have h := hd j (hh j hj) i (mem_insert_self _ _) (by rintro rfl; contradiction)
      have hn := disjoint_left.mp h hk
      simp [ends] at hn
      exact mem_erase.mpr ⟨hn.2, mem_erase.mpr ⟨hn.1, hv j (hh j hj) hk⟩⟩
    obtain ⟨M, hM, hm, hc⟩ := ih (fun j hj => hp j (hh j hj))
      (fun j hj k hk => hd j (hh j hj) k (hh k hk)) _ hV
    have hx := hv i (mem_insert_self _ _)
    refine ⟨e i :: M, .pair (hx (by simp [ends])) (hx (by simp [ends]))
      (hp i (mem_insert_self _ _)) hM, ?_, ?_⟩
    · intro p h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨i, mem_insert_self _ _, rfl⟩
      obtain ⟨j,hj,hp⟩ := hm p h
      exact ⟨j, hh j hj, hp⟩
    · rw [sum_insert hi, ← hc]
      simp only [Crossing.crossing, Crossing.edgeSum, Nat.cast_add]
      congr 1
      by_cases he : X (e i).1 a = X (e i).2 a <;> simp [flag, split, he]

/-- Numbers of choices and sizes of sets are related by literal
endpoint incidence, including the final pair that ends the epoch. -/
structure Cover (ι T : Type*) (lost : Ω → Prop) where
  slot : Epoch.Selections Ω ι T
  edge : ι → L × L
  keep : ι → Ω → Prop
  different : ∀ i, (edge i).1 ≠ (edge i).2
  fresh : ∀ x, 0 < μ.p x → ∀ i, slot.active i x → ∀ j, slot.active j x →
    i ≠ j → Disjoint (ends (edge i)) (ends (edge j))
  nested : ∀ i x, slot.active i x → ¬keep i x → lost x
  ordinary : ∀ i a, 0 < μ.p a → slot.active i a →
    9 / 10 * born μ X (edge i) ≤ prob (kernel μ (slot.view i) a) (split X (edge i))
  exception : ∀ i a, 0 < μ.p a → slot.active i a →
    prob (kernel μ (slot.view i) a) (fun x => split X (edge i) x ∧ keep i x)
      ≤ born μ X (edge i) / 2

namespace Cover
variable {μ X} {lost : Ω → Prop} (A : Cover μ X ι T lost) {n : ℕ} {s : Scale}
  {z : Bool → L}

def active (x : Ω) := univ.filter (fun i => A.slot.active i x)
def vertices (x : Ω) := (A.active x).biUnion (fun i => ends (A.edge i))
def size (x : Ω) : ℝ := (A.vertices x).card

omit [Fintype L] in
theorem vertices_le (x : Ω) : A.size x ≤ 2 * A.slot.tally x := by
  have h := card_biUnion_le (s := A.active x) (t := fun i => ends (A.edge i))
  have h₂ : ∀ i ∈ A.active x, (ends (A.edge i)).card ≤ 2 := by
    intro i _
    rw [ends, card_insert_of_notMem (by simp [A.different])]
    simp
  have he : (A.active x).card = A.slot.tally x := by
    simp only [Epoch.Selections.tally, flag, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, active]
  rw [← he, size, vertices]
  have hc := h.trans (sum_le_sum h₂)
  rw [sum_const, smul_eq_mul, mul_comm] at hc
  exact_mod_cast hc

/-- Pairs outside this band are deactivated. -/
def inBand (q : ι → Levels n) (l : Levels n) : Epoch.Selections Ω ι T where
  view := A.slot.view
  active i x := A.slot.active i x ∧ q i = l
  publicChoice i a b he := and_congr (A.slot.publicChoice i a b he) Iff.rfl

omit [Fintype L] in
theorem sum_band (q : ι → Levels n) (x : Ω) :
    ∑ l, (A.inBand q l).tally x = A.slot.tally x := by
  unfold Epoch.Selections.tally
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : A.slot.active i x <;> simp [flag, inBand, h]

theorem band_hard (V : FilterBirth.Valid X z s n μ)
    (q : ι → Levels n) (hq : ∀ i, born μ X (A.edge i) ≤ unit (q i))
    (l : Levels n) (a : Ω) (ha : 0 < μ.p a) :
    ∑ i, flag ((A.inBand q l).hit (fun i => split X (A.edge i)) i) a ≤
      FilterBirth.bound s * unit l := by
  let I := univ.filter fun i => (A.inBand q l).active i a
  have hh (i : ι) (hi : i ∈ I) := (mem_filter.mp hi).2
  obtain ⟨M, hm, hp, hc⟩ := make_matching X a A.edge I (fun i _ => A.different i)
    (fun i hi j hj => A.fresh a ha i (hh i hi).1 j (hh j hj).1)
    univ (fun _ _ => subset_univ _)
  have hu : Crossing.Uses (FilterBirth.close X μ.p (unit l)) M := by
    intro i j he
    obtain ⟨k, hk, hke⟩ := hp (i,j) he
    have h := hq k
    rw [(hh k hk).2, hke] at h
    exact h
  apply le_trans _ (V.matching l a ha M hm hu)
  rw [hc]
  unfold I
  rw [sum_filter]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  by_cases h : (A.inBand q l).active i a <;> simp [flag, Epoch.Selections.hit, h]

def band (V : FilterBirth.Valid X z s n μ) (q : ι → Levels n)
    (hq : ∀ i, born μ X (A.edge i) ≤ unit (q i) ∧ unit (q i) ≤ 2 * born μ X (A.edge i))
    (l : Levels n) : Epoch.Band μ ι T (FilterBirth.bound s) lost where
  choices := A.inBand q l
  split i := FilterEpoch.split X (A.edge i)
  keep := A.keep
  d i := max (unit l / 2) (born μ X (A.edge i))
  v := unit l
  pos := unit_pos l
  band _ := le_max_left _ _
  hard := A.band_hard V q (fun i => (hq i).1) l
  removed i a h := A.nested i a h.1
  trigger i a ha h := by
    have h₁ : unit l ≤ 2 * born μ X (A.edge i) := h.2 ▸ (hq i).2
    rw [max_eq_right (by linarith : unit l / 2 ≤ born μ X (A.edge i))]
    exact ⟨A.ordinary i a ha h.1, A.exception i a ha h.1⟩

omit [Fintype ι] [Fintype L] in
theorem levels (hn : 2 ≤ n) (floor : ∀ i, 1 / (n : ℝ)^3 ≤ born μ X (A.edge i)) :
    ∃ q : ι → Levels n, ∀ i, born μ X (A.edge i) ≤ unit (q i) ∧
      unit (q i) ≤ 2 * born μ X (A.edge i) := by
  refine Classical.axiom_of_choice fun i => round_up hn (floor i) ?_
  exact (prob_le_one μ.nonneg μ.total _).trans (by norm_num)

end Cover

end
end SFM.FilterEpoch
