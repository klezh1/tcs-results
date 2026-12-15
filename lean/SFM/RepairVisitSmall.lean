module

public import SFM.RepairPeaksBill
public import SFM.MeasuredSampleVisitSupport

/-!
# Uniform finite catalogue and observation ceilings

This bound uses the entire carrier as the exception count. The
strictly smaller number of distinct pairs is needed only in the
oracle bill, not in the finite public catalogue.
-/

@[expose] public section
namespace SFM.PriceTransport.Model.Visit

open Finset MeasuredSample RestrictionAudit Repair Repair.Phases.Scores InformationCost
open MeasuredSample.Mesh.Bin
open scoped Classical
noncomputable section

variable {n m : ℕ} {ι κ Z : Type} [Fintype ι] [Fintype κ] [Fintype Z]
    [DecidableEq ι] [DecidableEq κ] {s : Budget.Scale}
    (B : Model (Fin m) (Fin n) ℕ κ Z) (A : Model (Fin m) (Fin n) ℕ ι Z)
    (U : Finset (Fin m)) (j d : ℕ) (D : ι → ι → ℝ) (C₀ L₀ : ℝ)
    (hg : Mesh.Geometry D A.radii A.fields C₀ L₀)

local notation "V" => standard B A U j d D C₀ L₀ hg

theorem standard_coarse (h : Large s n) (hm : m ≤ n)
    (hz : Fintype.card Z ≤ overhead n ^ 32) (hd : Dyadic.Good s d)
    (hj : j ≤ jumpCap s) :
    (V).base.card + (V).bankCalls ≤ n^40 ∧ (V).Small (n^40) := by
  have he : Fintype.card (Fin m) ≤ n := (Fintype.card_fin _).le.trans hm
  have ha : Fintype.card (Fin m) ≤ n+1 := he.trans (Nat.le_succ _)
  have hn := Limits.dyadic_depth h hd (N := d) (by omega)
  obtain ⟨hl,hr,hk⟩ := Limits.parameters n
  obtain ⟨hq,hb,hg'⟩ := Limits.paid_bank h ha hz hl hr hk hn (Limits.any_book B) (2*n)
  obtain ⟨h₁,h₂,h₃⟩ := Limits.paid_phase h ha hz hl hr hk hn (overhead_one n) U.card j (2*n)
  have hu : U.card ≤ n := (card_le_univ _).trans he
  have hv := Limits.coarse_phase h hu hj
  have hw := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hv
  have hs : (univ.image B.old).card ≤ n := card_image_le.trans (card_univ.le.trans he)
  have hx := Limits.coarse_bank h
    (show 2 * (univ.image B.old).card + Fintype.card (Fin m) + 1 ≤ 3*n+1 by omega)
  have hy := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hx
  exact ⟨hq.trans hy, (Nat.le_add_left _ _).trans (hq.trans hy),hb.trans hx,hg'.trans hy,
    h₁.trans hw,h₂.trans hv,h₃.trans hw,
    standard_support B A U j d D C₀ L₀ hg h hm hz hd⟩

theorem standard_small (h : Large s n) (hm : m ≤ n)
    (hz : Fintype.card Z ≤ overhead n ^ 32) (hd : Dyadic.Good s d)
    (hj : j ≤ jumpCap s) : (V).Small (n^40) :=
  (standard_coarse B A U j d D C₀ L₀ hg h hm hz hd hj).2

private theorem total_length {x y z w q r W : ℕ} (hn : 32 ≤ n)
    (hw : W ≤ n^40) (ha : x + y ≤ n^40) (hb : z ≤ n^40) (hc : w ≤ n^40)
    (hq : q ≤ n^40) (hr : r ≤ n) :
    W + x + y + r*w + (z + r*(w+q)) + 2 ≤ n^50 := by
  have hp : 1 ≤ n := by omega
  have hu : 1 ≤ n^40 := Nat.one_le_pow _ _ hp
  have hv : n^40 ≤ n*n^40 := Nat.le_mul_of_pos_left _ hp
  have ht := Nat.mul_le_mul hr hc
  have hd := Nat.mul_le_mul hr (Nat.add_le_add hc hq)
  rw [mul_add n] at hd
  have he : 10*(n*n^40) ≤ n^50 := by
    rw [← pow_succ',show 50 = 9 + 41 by decide,pow_add n 9 41]
    exact Nat.mul_le_mul_right _ ((show 10 ≤ (32:ℕ)^9 by decide).trans
      (Nat.pow_le_pow_left hn _))
  omega

theorem standard_length (h : Large s n) (hm : m ≤ n)
    (hz : Fintype.card Z ≤ overhead n ^ 32) (hd : Dyadic.Good s d)
    (hj : j ≤ jumpCap s) {W : Finset (Finset (Fin n))} (hw : W.card ≤ n^40)
    (l : History (Fin n)) (a : Option (B.Bank d)) :
    (V).charge l W a + (V).lengthBits a + 2 ≤ n^50 := by
  let v := standard B A U j d D C₀ L₀ hg
  obtain ⟨hb,hc⟩ := standard_coarse B A U j d D C₀ L₀ hg h hm hz hd hj
  have hr : v.r+1 ≤ n := by
    refine le_trans ?_ (Limits.overhead_le h)
    change 305 * Sparse.levels (2*n)+1 ≤ 2^20 * Sparse.levels (2*n)
    have := Sparse.levels_pos (2*n)
    omega
  have hx : (fresh l (v.required W)).length ≤ W.card + v.base.card :=
    (fresh_card _ _).trans ((card_union_le _ _).trans_eq (Nat.add_comm _ _))
  have hy : v.bankQ a ≤ v.bankCalls := by cases a <;> simp [bankQ]
  have hz' : v.bankB a ≤ v.bankBits := by cases a <;> simp [bankB]
  have hi : v.signals ≤ n^40 := hc.signals
  have hj' : v.queries ≤ n^40 := hc.queries
  have hk : v.μ.support.card ≤ n^40 := hc.phases
  have hb' : v.base.card + v.bankCalls ≤ n^40 := hb
  have hu : v.bankBits ≤ n^40 := hc.bankBits
  change (fresh l (v.required W)).length + v.bankQ a + (v.r+1) * v.queries +
    (v.bankB a + (v.r+1)*(v.signals + v.μ.support.card)) + 2 ≤ _
  have ht := total_length h.hn hw hb' hu (max_le hi hj') hk hr
  refine le_trans ?_ ht
  gcongr
  · exact le_max_right _ _
  · exact le_max_left _ _

end
end SFM.PriceTransport.Model.Visit
