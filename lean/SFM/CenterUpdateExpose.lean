module

public import SFM.CenterUpdateLocal

/-!
# The exposure count and its exact localization

An elementary packing argument bounds the number of expanded birth
intervals per mark. The resulting set of labels pays for both angle
changes and order changes among equal angles.
-/

@[expose] public section
namespace SFM.CenterUpdate.Slabs
open Finset Budget
open scoped Classical
noncomputable section

variable {α σ : Type*} {x c c' : α → ℝ} {w g R ζ k : ℝ} {Z Z' : Finset α}
    (B : Slabs σ x w g)

theorem packed (A : Finset σ) {a b : ℝ} (hab : a ≤ b)
    (hl : ∀ z ∈ A, a ≤ B.lo z) (hu : ∀ z ∈ A, B.hi z ≤ b) :
    (A.card : ℝ) * (3*w/4) ≤ b - a := by
  induction A using Finset.strongInductionOn generalizing a with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hn
    · simpa using sub_nonneg.mpr hab
    obtain ⟨z,hz,hmin⟩ := exists_min_image A B.lo hn
    have hlo (t : σ) (ht : t ∈ A.erase z) : B.hi z ≤ B.lo t := by
      obtain ⟨hne,ht'⟩ := mem_erase.mp ht
      rcases B.apart z t hne.symm with hh | hh
      · exact hh
      · linarith only [hh,hmin t ht',B.wide t,B.width]
    have h := ih _ (erase_ssubset hz) (hu z hz) hlo (fun _ ht => hu _ (mem_of_mem_erase ht))
    have hh : (A.card : ℝ) = ((A.erase z).card : ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one hz).symm
    rw [hh]
    linarith only [h,B.wide z,hl z hz]

variable [Fintype σ]

def hits (R : ℝ) (i : α) :=
  univ.filter fun z => x i + 20*R ≥ B.lo z ∧ B.hi z + 20*R ≥ x i

theorem hit_count (hR : w ≤ R) (i : α) :
    ((B.hits R i).card : ℝ) * w ≤ 64 * R := by
  have h := B.packed (B.hits R i) (a := x i - 22*R) (b := x i + 22*R)
    (by linarith only [B.width,hR]) (fun z hz => by
      have hh := (mem_filter.mp hz).2.2
      linarith only [B.narrow z,hh,hR,B.width]) (fun z hz => by
      have hh := (mem_filter.mp hz).2.1
      linarith only [B.narrow z,hh,hR,B.width])
  linarith only [h,hR,B.width]

variable [Fintype α]

def labels (z : σ) := univ.filter (B.inside z)

omit [Fintype σ] in
theorem mem_labels {z : σ} {i : α} : i ∈ B.labels z ↔ B.inside z i := by simp [labels]

def exposed (Z : Finset α) (R : ℝ) :=
  Z ∪ Z.biUnion fun i => (B.hits R i).biUnion B.labels

theorem exposed_iff {i : α} :
    i ∈ B.exposed Z R ↔ i ∈ Z ∨ ∃ z, B.inside z i ∧ ¬ B.safe Z R z := by
  simp only [exposed,mem_union,mem_biUnion,mem_labels,hits,mem_filter,mem_univ,true_and]
  have iff' (z : σ) : ¬ B.safe Z R z ↔
      ∃ j ∈ Z, x j + 20*R ≥ B.lo z ∧ B.hi z + 20*R ≥ x j := by
    simp [safe,not_or,ge_iff_le]
  simp only [iff']
  exact or_congr Iff.rfl
    ⟨by rintro ⟨j,hj,z,hz,hi⟩; exact ⟨z,hi,j,hj,hz⟩,
     by rintro ⟨z,hi,j,hj,hz⟩; exact ⟨j,hj,z,hz,hi⟩⟩

theorem count_biUnion {β γ : Type*} (A : Finset β) (f : β → Finset γ)
    {K : ℝ} (hk : ∀ i ∈ A, ((f i).card : ℝ) ≤ K) :
    ((A.biUnion f).card : ℝ) ≤ A.card * K := by
  refine (Nat.cast_le.mpr (card_biUnion_le : (A.biUnion f).card ≤ ∑ i ∈ A, (f i).card)).trans ?_
  rw [Nat.cast_sum]
  simpa using sum_le_sum hk

theorem exposure_count (hR : w ≤ R) (hk : 0 ≤ k)
    (hsmall : ∀ z, ((B.labels z).card : ℝ) ≤ k) (Z : Finset α) :
    ((B.exposed Z R).card : ℝ) ≤ Z.card + (Z.card : ℝ) * ((64*R/w)*k) := by
  unfold exposed
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  refine add_le_add le_rfl (count_biUnion _ _ (fun i _ => ?_))
  exact (count_biUnion (B.hits R i) B.labels (fun z _ => hsmall z)).trans
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ B.width).mpr (B.hit_count hR i)) hk)

theorem exposure_scaled (s : Scale) (hw : s.p (-31999681) ≤ w)
    (hw' : w ≤ s.p (-31360000))
    (hsmall : ∀ z, ((B.labels z).card : ℝ) ≤ s.p 32000)
    (hz : (Z.card : ℝ) ≤ s.p 2240000) :
    ((B.exposed Z (s.p (-31360000))).card : ℝ) ≤ s.p 2944000 := by
  have h₀ : 64 * s.p (-31360000) / w ≤ 64 * s.p 639681 := by
    rw [div_le_iff₀ B.width]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (mul_nonneg (by norm_num) (s.nn _)))
    rw [mul_assoc,s.mul]
    exact le_rfl
  refine (B.exposure_count hw' (s.nn 32000) hsmall Z).trans (le_trans
    (add_le_add hz (mul_le_mul hz (mul_le_mul_of_nonneg_right h₀ (s.nn _))
      (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (s.nn _)) B.width.le) (s.nn _))
      (s.nn _))) ?_)
  rw [mul_assoc 64, s.mul, mul_left_comm _ 64, s.mul]
  change s.p 2240000 + 64 * s.p 2911681 ≤ s.p 2944000
  linarith only [s.mono (show (2240000 : ℤ) ≤ 2911681 by decide),
    s.step_le (show (2911681 : ℤ) < 2911682 by decide),
    s.step_le (show (2911682 : ℤ) < 2944000 by decide),s.nn 2911681]

theorem outside_tag (hZ : Z ⊆ Z') {i : α} (hi : i ∉ B.exposed Z' R) :
    B.tag Z R i = B.tag Z' R i := by
  cases ht : B.tag Z' R i with
  | some z =>
    have hh := B.tag_some.mp ht
    exact B.tag_some.mpr ⟨hh.1,fun j hj => hh.2 j (hZ hj)⟩
  | none =>
    cases ht' : B.tag Z R i with
    | none => rfl
    | some z =>
      have hh := B.tag_some.mp ht'
      have hs : B.safe Z' R z := by
        by_contra hn
        exact hi (B.exposed_iff.mpr (Or.inr ⟨_,hh.1,hn⟩))
      have he := B.tag_some.mpr (show B.holds Z' R i z from ⟨hh.1,hs⟩)
      rw [ht] at he
      cases he

theorem outside (hZ : Z ⊆ Z') (h : Positions x Z R c) (h' : Positions x Z' R c')
    {rep rep' : α → α} (hr : ∀ i ∉ Z, rep i = i) (hr' : ∀ i ∉ Z', rep' i = i)
    (round : ℝ → ℝ) {i : α} (hi : i ∉ B.exposed Z' R) :
    B.angle Z R c round i = B.angle Z' R c' round i ∧
      B.key Z R c rep i = B.key Z' R c' rep' i := by
  have hn' : i ∉ Z' := fun h => hi (B.exposed_iff.mpr (Or.inl h))
  have hn : i ∉ Z := fun h => hn' (hZ h)
  have ht := B.outside_tag hZ hi
  constructor
  · rw [angle,angle,score,score,ht,h.fixed _ hn,h'.fixed _ hn']
  · rw [key,key,ht,h.fixed _ hn,h'.fixed _ hn',hr _ hn,hr' _ hn']

theorem exposed_near (hR : w ≤ R) (h : Positions x Z R c)
    {round : ℝ → ℝ} (hf : ∀ y, 0 ≤ y → y ≤ 1 → |round y - y| ≤ ζ) (hζ : ζ ≤ w)
    {i : α} (hi : i ∈ B.exposed Z' R) :
    ∃ j ∈ Z', |B.angle Z R c round i - x j| ≤ 32*R := by
  have hn : ∃ j ∈ Z', |x i-x j| ≤ 24*R := by
    rcases B.exposed_iff.mp hi with hi' | ⟨z,hz,hs⟩
    · exact ⟨i,hi',by rw [sub_self,abs_zero]; linarith only [hR,B.width]⟩
    unfold safe at hs
    push Not at hs
    obtain ⟨j,hj,h₁,h₂⟩ := hs
    refine ⟨j,hj,abs_le.mpr ?_⟩
    constructor <;> linarith only [h₁,h₂,hz.1,hz.2,B.narrow z,hR,B.width]
  obtain ⟨j,hj,hij⟩ := hn
  refine ⟨j,hj,?_⟩
  linarith only [abs_sub_le (B.angle Z R c round i) (c i) (x j),abs_sub_le (c i) (x i) (x j),
    B.angle_near (B.width.le.trans hR) h hf i,h.nearby i,hij,hR,hζ,B.width]

theorem count_angles (hr : 0 ≤ R) (h : Positions x Z R c) (hb : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (round : ℝ → ℝ) :
    (univ.image (B.angle Z R c round)).card ≤
    (univ.image (B.angle ∅ R x round)).card + (B.exposed Z R).card := by
  have h₀ : Positions x ∅ R x := ⟨hb,fun i => by simp; linarith only [hr],fun _ _ => rfl⟩
  let f := B.angle Z R c round
  have hs : univ.image f ⊆ (univ.image (B.angle ∅ R x round)) ∪ (B.exposed Z R).image f := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    by_cases hi : i ∈ B.exposed Z R
    · exact mem_union.mpr (Or.inr (mem_image_of_mem _ hi))
    · have he := (B.outside (rep := id) (rep' := id) (empty_subset _) h₀ h
        (fun _ _ => rfl) (fun _ _ => rfl) round hi).1
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨i,mem_univ _,he⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

end
end SFM.CenterUpdate.Slabs
