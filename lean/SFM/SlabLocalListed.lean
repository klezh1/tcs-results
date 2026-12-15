module

public import SFM.SlabLocalCenter
public import SFM.FiniteMenuStockSize

/-!
# Exact scale coefficients at padded sizes

The finite list of rational powers covers all three slab coefficients.
Hence the paid terms of a real visit follow directly from the two
aggregate bills at the controller's padded size.
-/

@[expose] public section
namespace SFM.FiniteMenu.Padding.Size
open Finset
open scoped Classical

variable {n : ℕ} (D : Size n) {M : Global D.m}

theorem stock_fixed (hM : M.Sized) {i : ℤ}
    (lo : -2^64 ≤ i) (hi : i ≤ 2^64) : Listed M.numbers (D.scale.p i) := by
  have hn : 2 ≤ D.m := (le_trans (by decide : 2 ≤ 32) D.large).trans D.root_le
  have h : (2:ℤ)^64 ≤ (D.m : ℤ)^64 :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn) _
  exact D.stock_power hM (mem_Icc.mpr ⟨(neg_le_neg h).trans lo,hi.trans h⟩)

end SFM.FiniteMenu.Padding.Size

namespace SFM.Prior.Control.Center
open Finset RestrictionAudit Slab LiveProgress FiniteMenu
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι β : Type} [Fintype ι] [LinearOrder β] {D : Padding.Size n}
    {g : Ground D.m} {G : Grid D.scale D.m} {C : Ground D.m → Type}
    {π : Input D.m ι} {u : Desk T G ι C} {hu : u.positive} {b : ℕ}
    {E : Epoch g ι} {f : File D.scale G ι C g}
    (P : Center π u hu b E f) {M : Global D.m}
    (h : f.Certified M π b u)
    (reply : LiveProgress.Reply P.law (fun i => (π.sample i).val) M.target u.paid)
    (hc : P.Thresholds)
    {r : Fin E.live.size ↪ β} {t : Scale P.projection.active.Index}
    (V : (P.reached h reply hc).site.Measurements r t)

theorem priced (hM : M.Sized)
    (hw : t.w = D.scale.p (-31999680)) (hg : t.g₀ = D.scale.p (-32000704))
    (hk : t.κ = D.scale.p (-1025))
    (hB : LiveProgress.Reply.Paid (ν := P.law) (f := fun i => (π.sample i).val)
      (l := u.paid) M.sums V.B)
    (hm : LiveProgress.Reply.Paid (ν := P.law) (f := fun i => (π.sample i).val)
      (l := u.paid) M.sums V.M) :
    V.frame.PaidTerms M (fun i => (π.sample i).val) u.paid := by
  refine P.paid_terms h reply hc V ?_ ?_ ?_ hB hm
  · rw [hw]
    exact D.stock_fixed hM (by decide) (by decide)
  · rw [hg]
    exact D.stock_fixed hM (by decide) (by decide)
  · rw [hk]
    exact D.stock_fixed hM (by decide) (by decide)

end
end SFM.Prior.Control.Center
