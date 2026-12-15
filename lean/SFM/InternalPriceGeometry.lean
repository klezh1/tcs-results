module

public import SFM.InternalPriceInstallFamily
public import SFM.CenterUpdateHost
public import SFM.CenterUpdateFrame
public import SFM.LiveProgressChoice

/-!
# Geometry of the price tests on an active restriction

One rounded position on any current atom is the position of an actual
representative. The same physical layout supplies the region sizes and
the logarithmic depth even after a change of representatives.
-/

@[expose] public section
namespace SFM.CenterUpdate.Current.Active
open Finset InternalPrice LiveProgress.Reset FilterTail
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ]
  {s : Budget.Scale} {H : Current s V Ω σ κ} [Fintype α] [DecidableEq α] (P : H.Active α)

theorem profile_count (h : ((univ.image H.q).card : ℝ) ≤ 863 * s.p 31999680) :
    ((univ.image P.layout.q).card : ℝ) ≤ 863 * s.p 31999680 := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) h
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨P.mark i,mem_univ _,rfl⟩

theorem price_size (i : H.Survivor) : (P.layout.region i).card ≤ slabSize s := by
  rw [P.layout_region]
  exact Nat.cast_le.mp ((P.region_bound i).trans (Nat.le_ceil _))

theorem price_depth {n p : ℕ} (R : Install.Reserve s n p) (h : Fintype.card α ≤ n) :
    (P.layout.depth : ℝ) ≤ s.p 1 := by
  have hi : Fintype.card P.Index ≤ n := by
    rw [Fintype.card_coe]
    exact card_image_le.trans (card_univ.le.trans h)
  exact (le_add_of_nonneg_right zero_le_one).trans (R.depth hi)

variable (k : κ)

theorem price_gap : (Design.scale P k).g₀⁻¹ ≤ s.p 32000705 := by
  change (s.p (-32000704))⁻¹ ≤ _
  rw [← one_div,div_le_iff₀ (s.positive _),s.mul]
  exact s.pzero.symm.le.trans (s.mono (by decide))

theorem price_width : (Design.scale P k).w⁻¹ ≤ s.p 31999681 := by
  change (s.p (-31999680))⁻¹ ≤ _
  rw [← one_div,div_le_iff₀ (s.positive _),s.mul]
  exact s.pzero.symm.le.trans (s.mono (by decide))

end
end SFM.CenterUpdate.Current.Active
