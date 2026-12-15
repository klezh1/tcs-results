module

public import SFM.BaseFieldRegion
public import SFM.SlabTilt
import Mathlib.Tactic.Positivity

/-!
# Charging all omitted primary windows

At most one omitted positive window uses each direction, slab and
parity. Zero masses require no certificate of an occupied enlargement.
The resulting pointwise estimate uses the actual quotient table and the
same slab widths as the rest of the argument.
-/

@[expose] public section
namespace SFM.BaseField.Windows
open Finset Widths Folds Slab SlabSlack
noncomputable section

variable {N n : ℕ} {ζ : ℝ} {R : Grids N n}
  {σ : Type*} [Fintype σ] {W : Type*} [Fintype W]

def parity (i : ℤ) : Bool := decide (i % 2 = 0)

theorem parity_eq {i j : ℤ} (he : parity i = parity j) : i % 2 = j % 2 := by
  by_cases hi : i % 2 = 0
  · have hj : j % 2 = 0 := by simpa [parity,hi] using he
    exact hi.trans hj.symm
  · have hj : j % 2 ≠ 0 := by simpa [parity,hi] using he
    omega

def tag (x : Index ζ R) (z : σ) := (x.1, z, parity x.2)

omit [Fintype σ] [Fintype W] in
theorem tag_injective (hz : 0 < ζ) (x : W → Index ζ R) (hx : Function.Injective x)
    (z : W → σ) (point : σ → ℝ)
    (hi : ∀ a, inside (height ζ (x a).1) (x a).2 (point (z a))) :
    Function.Injective (fun a => tag (x a) (z a)) := by
  intro a b hab
  apply hx
  change tag (x a) (z a) = tag (x b) (z b) at hab
  generalize hza : z a = s, hzb : z b = t at hab
  have ha := hi a
  have hb := hi b
  rw [hza] at ha
  rw [hzb] at hb
  generalize x a = xa at ha hab ⊢
  generalize x b = xb at hb hab ⊢
  obtain ⟨d,i⟩ := xa
  obtain ⟨d',j⟩ := xb
  simp only [tag, Prod.mk.injEq] at hab
  obtain ⟨rfl, rfl, hp⟩ := hab
  have hij := Subtype.ext (unique_index (height_pos hz d) (parity_eq hp) ha hb)
  rw [hij]

omit [Fintype W] in
theorem positive_part {g : W → ℝ} [Fintype W] (hn : ∀ w, 0 ≤ g w) :
    (∑ w, g w) = ∑ w : {w // 0 < g w}, g w := by
  rw [← sum_subtype (univ.filter (fun w => 0 < g w)) (by simp)]
  exact (sum_subset (filter_subset _ _) fun w _ hw =>
    le_antisymm (le_of_not_gt (fun h => hw (mem_filter.mpr ⟨mem_univ _,h⟩))) (hn w)).symm

theorem omitted_sum (hz : 0 < ζ) (x : W → Index ζ R) (hx : Function.Injective x)
    (point L : σ → ℝ) (hL : ∀ z, 0 ≤ L z) {h₀ : ℝ} (hh : 0 ≤ h₀)
    (g : W → ℝ) (hn : ∀ w, 0 ≤ g w)
    (hpay : ∀ w, 0 < g w → ∃ z, inside (height ζ (x w).1) (x w).2 (point z) ∧
      g w ≤ h₀ * L z) :
    (∑ w, g w) ≤ 2 * (Fintype.card (Direction N n) : ℝ) * h₀ * ∑ z, L z := by
  classical
  let K := {w // 0 < g w}
  let j : K → Index ζ R := fun w => x w.val
  have hc (w : K) : ∃ z, inside (height ζ (j w).1) (j w).2 (point z) ∧
      g w.val ≤ h₀ * L z := hpay w.val w.property
  choose z hi hu using hc
  let e (w : K) := tag (j w) (z w)
  let cost (a : Direction N n × σ × Bool) := h₀ * L a.2.1
  have he : Function.Injective e :=
    tag_injective hz j (fun a b h => Subtype.ext (hx h)) z point hi
  rw [positive_part hn]
  calc
    _ ≤ ∑ w : K, cost (e w) := sum_le_sum (fun w _ => hu w)
    _ = ∑ a ∈ univ.image e, cost a := (sum_image he.injOn).symm
    _ ≤ ∑ a, cost a := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun a _ _ => mul_nonneg hh (hL _))
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, Fintype.card_bool, Nat.cast_ofNat, cost, sum_const, nsmul_eq_mul,
        card_univ, ← mul_sum]
      ring

variable {α ι β : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β}

omit [Fintype σ] in
/-- For every threshold of an omitted window the slab's cut width
controls the full quotient profile. -/
theorem slab_sweep (V : Visit D r) (z : σ) {φ : ι → ℝ}
    {x δ h : ℝ} {j : ℤ} {T : Finset ℝ}
    (hs : Isolated D.q (Competitor.preceding D z) (Competitor.including D z) x δ)
    (hh : 2*h ≤ δ) (hx : inside h j x) (hl : lo h j ∈ T) (hu : hi h j ∈ T)
    (hφ : ∀ a, |φ a| ≤ h/4) :
    sweep T (lo h j) (hi h j) (profile (Competitor.table D.A V.f) D.q φ) ≤ h * V.L z :=
  hs.sweep_le hh hx hl hu hφ
    (Competitor.table_submodular D.A V.submodular (Competitor.partition_of_perm D (.refl _)).separate)
      (Competitor.visit_width V z)

end
end SFM.BaseField.Windows
