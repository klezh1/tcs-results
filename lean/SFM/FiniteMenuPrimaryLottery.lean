module

public import SFM.FiniteMenuPrimary
public import SFM.FiniteMenuLottery

/-!
# One disclosed draw for all primary trials

The public alphabet has a hard ceiling from the number of threshold
cells, phases and repetitions. Every realized positive profile selects
the correct law. At zero mass the launch bit is false, and the law is
ignored. No new query or ratio signal is needed once the crossed masks
are paid.
-/

@[expose] public section
namespace SFM.FiniteMenu

open Finset Kernels SlabSlack BaseField Widths Folds
open scoped Classical
noncomputable section

/-- A lottery packaged together with its abstract finite-support law. -/
structure PublicDraw (X : Type*) (K : ℕ) where
  abstractLaw : SlabSlack.Law X
  codes : Lottery abstractLaw K

def PublicDraw.cap {X : Type*} {K : ℕ} (fallback : SlabSlack.Law X)
    (hk : fallback.support.card ≤ K) (μ : SlabSlack.Law X) : PublicDraw X K :=
  if h : μ.support.card ≤ K then ⟨μ, Lottery.ofBound _ h⟩
  else ⟨fallback, Lottery.ofBound _ hk⟩

theorem PublicDraw.cap_eq {X : Type*} {K : ℕ} (fallback : SlabSlack.Law X)
    (hk : fallback.support.card ≤ K) {μ : SlabSlack.Law X} (hm : μ.support.card ≤ K) :
    (PublicDraw.cap fallback hk μ).abstractLaw = μ := by
  rw [PublicDraw.cap, dite_eq_left hm]

namespace Trial
variable {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α]
  {R : Finset ℝ} {a δ : ℝ} {n m N d K r : ℕ} {G : Finset (Form Q)} {h : List Q}

theorem mesh_count (hm : Mesh R a δ n) :
    (R.filter fun t => a < t ∧ t ≤ tick a δ n).card ≤ n := by
  have hs : (R.filter fun t => a < t ∧ t ≤ tick a δ n) ⊆
      (range n).image (fun i => tick a δ (i+1)) := by
    intro t ht
    obtain ⟨ht, hl, hr⟩ := mem_filter.mp ht
    rw [← tick_zero a δ] at hl
    have e : ∃ j, 0 < j ∧ j ≤ n ∧ tick a δ j = t := by
      rcases hr.eq_or_lt with e | e
      · exact ⟨n, (tick_increasing a hm.pos).lt_iff_lt.mp (hl.trans_eq e), le_rfl, e.symm⟩
      obtain ⟨j, hj, hj', he⟩ := hm.index le_rfl ht hl e
      exact ⟨j,hj,hj'.le,he⟩
    obtain ⟨j,hj,hj',he⟩ := e
    exact mem_image.mpr ⟨j-1, mem_range.mpr (by omega), by simpa [Nat.sub_add_cancel hj]⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)

theorem trial_count (hm : Mesh R a δ n) (ha : a ∈ R) (hb : tick a δ n ∈ R)
    (hab : a < tick a δ n) (hm' : 0 < m) (r : ℕ) :
    (trials (joint (thresholdLaw ha hb hab) (shifts hm')) r).support.card ≤ (n*m)^r := by
  simp only [trials, Fintype.card_piFinset_const, joint, card_product, thresholdLaw,
    shifts, card_univ, Fintype.card_fin]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (mesh_count hm)) _

variable (q φ : α → ℝ) (proj : Finset α → Q)

theorem primary_lottery (hm : Mesh R a δ n) (ha : a ∈ R) (hb : tick a δ n ∈ R)
    (hab : a < tick a δ n) (hm' : 0 < m) (hn : n ≤ N) (hd : 2 * n ≤ 2 ^ d)
    (hg : primaryMenu Q N d ⊆ G) (paid : Repair.primary q φ proj ⊆ h.toFinset)
    (hk : (n*m)^r ≤ K) :
    ∃ read : Menu.Signs ↥G → Bool × PublicDraw (Fin r → ℝ × Fin m) K,
      ∀ (w : Q → ℝ) (off : ℝ) (hf : IsSubmodular (fun A => w (proj A) - off)),
        let b := sweep R a (tick a δ n) (profile (fun A => w (proj A) - off) q φ)
        let out := read (observe G w h)
        (out.1 = true ↔ 0 < b) ∧
        ∀ hp : 0 < b, out.2.abstractLaw =
          trials ((primary hf q φ ha hb hab hm' hp).publicDraw
            (primary_covers hf q φ ha hb hab hm' hp (Repair.mesh_covers hm hd))) r := by
  obtain ⟨law,hlaw⟩ := primary_draw q φ proj hm ha hb hab hm' hn hd hg paid
  let fallback := trials (joint (thresholdLaw ha hb hab) (shifts hm')) r
  have hcard : fallback.support.card ≤ K := (trial_count hm ha hb hab hm' r).trans hk
  have hmem : Repair.meshTotal q φ proj a δ n ∈ G :=
    hg (subset_expand (primaryInputs Q N) (weights ∅ d) 2 (integral_mem q φ proj hn a δ))
  let read := fun v : Menu.Signs ↥G =>
    (!(v ⟨_,hmem⟩).2, PublicDraw.cap fallback hcard (trials (law v) r))
  refine ⟨read, fun w off hf => ?_⟩
  constructor
  · dsimp only [read]
    rw [observe_form hmem (Repair.meshTotal_paid q φ proj a δ n paid) w,
      ← Repair.meshTotal_eval q φ proj hm w off]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le,
      mul_pos_iff_of_pos_left hm.pos]
  · intro hp
    dsimp only [read]
    rw [hlaw w off hf hp]
    exact PublicDraw.cap_eq fallback hcard hcard

end Trial
end
end SFM.FiniteMenu
