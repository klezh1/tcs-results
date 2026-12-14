module

public import JRP.Average
public import JRP.Private

/-! The hidden oracle has a strictly positive optimum on this instance. -/

@[expose] public section
namespace JRP.Oracle
open Finset
open scoped Classical
noncomputable section

theorem eligible_date {q r : ℕ} {z : Placement} (hz : eligible q r z)
    {j : Job} (hj : j ∈ jobs q r) : z j ∈ Icc 1 (calT q) := by
  have hsub := (mem_atoms.mp (mem_product.mp hj).1).1
  obtain ⟨⟨x, hx, h1⟩, y, hy, h2⟩ := hz j hj
  exact mem_Icc.mpr ⟨(mem_Icc.mp (hsub hx)).1.trans h1, h2.trans (mem_Icc.mp (hsub hy)).2⟩

theorem secret_singleton {q r : ℕ} (hq : 2 ≤ q) (hr : 0 < r)
    {l : Placement} (hl : l ∈ labels (jobs q r)) :
    ∃ j ∈ jobs q r, 0 < secret q r l {j} := by
  obtain ⟨X, hX, hpay⟩ := paying_atom hq
  obtain ⟨i, hfil⟩ := card_pos.mp hpay
  obtain ⟨hi, Y, hY, hs⟩ := mem_filter.mp hfil
  obtain rfl := mem_singleton.mp hY
  let j : Job := (Y, 0)
  have hT := calT_lower hq
  have ht : 0 < calT q := by omega
  have hj : j ∈ jobs q r := by
    refine mem_product.mpr ⟨hX, mem_range.mpr ?_⟩
    unfold copies
    positivity
  have hlabel : l j ∈ feature q i := hs ((mem_labels.mp hl).1 j hj)
  have hmem : j ∈ bucket (active (feature q i) {j}) l (l j) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_singleton_self _, hs⟩, rfl⟩
  refine ⟨j, hj, ?_⟩
  unfold secret
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨i, hi, ?_⟩
  unfold hidPart
  apply lt_min (by positivity)
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨l j, hlabel, lt_min (by positivity) (card_pos.mpr ⟨_, hmem⟩)⟩

theorem secret_pos {q r : ℕ} (hq : 2 ≤ q) (hr : 0 < r)
    {l : Placement} (hl : l ∈ labels (jobs q r))
    {z : Placement} (hz : eligible q r z) : 0 < cost q r (secret q r l) z := by
  obtain ⟨j, hj, hjp⟩ := secret_singleton hq hr hl
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  have hsub : {j} ⊆ order q r z (z j) :=
    singleton_subset_iff.mpr (mem_filter.mpr ⟨hj, rfl⟩)
  exact ⟨_, eligible_date hz hj, hjp.trans_le ((secret_good q r l).2.1 _ _ hsub)⟩

end
end JRP.Oracle
