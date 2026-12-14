module

public import JRP.Radix

/-!
# Projecting arbitrary physical service dates

The selected date may lie strictly between two points of the path.
Counting the path points beyond it still yields a level in the selected
hull. A score below the branching level comes from the child's own sector.
-/

@[expose] public section

namespace JRP
open Finset
open scoped Classical
noncomputable section

private theorem pt_anti {D a i j : ℕ} {x : Seq} (hx : x ∈ paths D a)
    (hij : i ≤ j) (hj : j ≤ D) : pt D a x j ≤ pt D a x i := by
  rcases hij.eq_or_lt with he | h
  · rw [he]
  · exact (pt_strict hx h hj).le

private theorem project_le_iff {D a i z : ℕ} {x : Seq}
    (hx : x ∈ paths D a) (hi : i ∈ Icc 1 D) :
    project D a x z ≤ i ↔ pt D a x i ≤ z := by
  obtain ⟨hi₁, hiD⟩ := mem_Icc.mp hi
  unfold project
  constructor
  · intro h
    by_contra! hz
    have hs : Icc 1 i ⊆ (Icc 1 D).filter (fun j => z < pt D a x j) := by
      intro j hj
      obtain ⟨hj₁, hji⟩ := mem_Icc.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hj₁, hji.trans hiD⟩,
        hz.trans_le (pt_anti hx hji hiD)⟩
    have hb := card_le_card hs
    rw [Nat.card_Icc] at hb
    omega
  · intro hz
    have hs : (Icc 1 D).filter (fun j => z < pt D a x j) ⊆ Ico 1 i := by
      intro j hj
      obtain ⟨hj, hzj⟩ := mem_filter.mp hj
      obtain ⟨hj₁, hjD⟩ := mem_Icc.mp hj
      refine mem_Ico.mpr ⟨hj₁, ?_⟩
      by_contra! hij
      exact hzj.not_ge ((pt_anti hx hij hjD).trans hz)
    have hb := card_le_card hs
    rw [Nat.card_Ico] at hb
    omega

private theorem le_project {D a i z : ℕ} {x : Seq}
    (hx : x ∈ paths D a) (hi : i ∈ Icc 1 D) (hz : z ≤ pt D a x i) :
    i ≤ project D a x z := by
  have hiD := (mem_Icc.mp hi).2
  have hs : Ico 1 i ⊆ (Icc 1 D).filter (fun j => z < pt D a x j) := by
    intro j hj
    obtain ⟨hj₁, hji⟩ := mem_Ico.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hj₁, hji.le.trans hiD⟩,
      hz.trans_lt (pt_strict hx hji hiD)⟩
  have hb := card_le_card hs
  rw [Nat.card_Ico] at hb
  unfold project
  omega

/-- The physical request has the same size and its service date is
bracketed by points at two of its selected levels. -/
private theorem physical_row {D a q : ℕ} {x : Seq} {F : Rule} {X : Finset ℕ}
    (hx : x ∈ paths D a) (hF : IsSel q (horizon D a) F)
    (hX : X ⊆ Icc 1 D) (hc : X.card = q) :
    (X.image (pt D a x)).card = q ∧
      (∃ i ∈ X, pt D a x i ≤ F (X.image (pt D a x))) ∧
      ∃ i ∈ X, F (X.image (pt D a x)) ≤ pt D a x i := by
  have hcard : (X.image (pt D a x)).card = q := by
    rw [card_image_of_injOn, hc]
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact ((pt_strict hx h (mem_Icc.mp (hX hj)).2).ne he.symm).elim
    · exact h
    · exact ((pt_strict hx h (mem_Icc.mp (hX hi)).2).ne he).elim
  have hdom : X.image (pt D a x) ⊆ Icc 1 (horizon D a) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact pt_mem hx (hX hi)
  obtain ⟨⟨u, hu, huF⟩, ⟨v, hv, hFv⟩⟩ := hF _ hdom hcard
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
  exact ⟨hcard, ⟨i, hi, huF⟩, ⟨j, hj, hFv⟩⟩

theorem along_sel {D a q : ℕ} {x : Seq} {F : Rule} (hx : x ∈ paths D a)
    (hF : IsSel q (horizon D a) F) : IsSel q D (along D a x F) := by
  intro X hX hc
  obtain ⟨_, ⟨i, hi, hiF⟩, ⟨j, hj, hFj⟩⟩ := physical_row hx hF hX hc
  exact ⟨⟨j, hj, le_project hx (hX hj) hFj⟩, ⟨i, hi, (project_le_iff hx (hX hi)).mpr hiF⟩⟩

theorem sector_bill {D a q m r c : ℕ} {x y : Seq} {F : Rule}
    (hx : x ∈ paths D a) (hF : IsSel q (horizon D a) F) (hy : Valid m D y r)
    (hr : 2 ≤ r) (hc : c < a) :
    scores q D (along D a (child x r c) F) y m r ⊆
      ((bill q F (test D a x (pref y m) r)) ∩ sector D a x r c).image
        (project D a (child x r c)) := by
  intro w hw
  obtain ⟨hw, hlt⟩ := mem_filter.mp hw
  obtain ⟨X, hX, rfl⟩ := mem_image.mp hw
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hX
  have hd : X ⊆ Icc 1 D := by
    intro i hi
    rcases mem_union.mp (hsub hi) with h | h
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp h
      obtain ⟨h₁, hkr⟩ := hy.2.1 k (mem_range.mp hk)
      exact mem_Icc.mpr ⟨h₁, hkr.le.trans hy.1⟩
    · obtain ⟨hri, hiD⟩ := mem_Icc.mp h
      exact mem_Icc.mpr ⟨by omega, hiD⟩
  let p := child x r c
  have hp : p ∈ paths D a := child_path hx hy.1 hc
  -- The chosen levels are either on this child path or on the shared prefix.
  have htest : X.image (pt D a p) ⊆ test D a x (pref y m) r := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    rcases mem_union.mp (hsub hi) with h | h
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨c, mem_range.mpr hc, mem_image.mpr ⟨i, h, rfl⟩⟩)
    · exact mem_union_left _ (mem_image.mpr
        ⟨i, h, (pt_child_eq (by omega) (mem_Icc.mp h).1).symm⟩)
  obtain ⟨hc', _, i, hi, hzi⟩ := physical_row hp hF hd hcard
  let z := F (X.image (pt D a p))
  refine mem_image.mpr ⟨z, mem_inter.mpr ⟨mem_image.mpr
    ⟨_, mem_powersetCard.mpr ⟨htest, hc'⟩, rfl⟩, ?_⟩, rfl⟩
  -- The projected level controls the lower endpoint of the sector.
  -- Feasibility of the physical date controls the upper endpoint.
  have hpred : r-1 ∈ Icc 1 D := mem_Icc.mpr ⟨by omega, (Nat.sub_le _ _).trans hy.1⟩
  have hlow : pt D a p (r-1) ≤ z :=
    (project_le_iff hp hpred).mp (Nat.le_sub_one_of_lt hlt)
  obtain ⟨hi₁, hiD⟩ := mem_Icc.mp (hd hi)
  have hhigh : z ≤ pt D a p 1 := hzi.trans (pt_anti hp hi₁ hiD)
  have hl := pt_child_sector hx hy.1 hc (i := r-1) (by omega)
  have hu := pt_child_sector hx hy.1 hc (i := 1) (by omega)
  exact mem_Ico.mpr ⟨(mem_Ico.mp hl).1.trans hlow, hhigh.trans_lt (mem_Ico.mp hu).2⟩

end
end JRP
