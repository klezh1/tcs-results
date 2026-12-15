module

public import SFM.InternalPriceInstallDesign
public import SFM.InternalPriceGeometry
public import SFM.InformationCostLargePrice
public import SFM.SparseMaskSize
public import SFM.FilterPrimarySegment

/-!
# The comparison budget for a primary direction

Every job of a parity uses the same augmented signed fields. Its
physical position is measured by the rounded price of an actual atom.
The bound therefore counts all jobs at once, including inactive ones.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot
open Widths InternalPrice InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α W : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] [Fintype W] (R : Design H k n d) (P : H.Active α)
  (v : Direction (Fintype.card V) d) {index : W → ℤ} (hp : Parity index)
  (x : ∀ w, Region (width v) (index w) P.layout.q)
  (hA : 0 < A) (t : W → ℝ × Fin (phases d))
  (T : ∀ w, (R.primaryScene P v (x w) hA (t w)).Design (block P.layout (width v) (index w)))

include hp in
def primary_installed
    (ht : ∀ w, (T w).Built (R.primaryScene P v (x w) hA (t w)).mainWitness
      (prior P.layout (width v) (index w)))
    (h : Large s n) (hm : Fintype.card V ≤ n+2) (hs : Fintype.card α ≤ n)
    (hk : ((univ.image H.q).card : ℝ) ≤ 863 * s.p 31999680) (hu : (A:ℝ) ≤ s.p 65) :
    Install.Family s n (fun w => (T w).acts) := by
  have hn : (863:ℝ) ≤ (pool n:ℝ) := by
    exact_mod_cast (show 863 ≤ 8194 by decide).trans (pool_min n)
  have hq := (P.profile_count hk).trans (mul_le_mul_of_nonneg_right hn (s.nn _))
  exact h.reserve_price.built P.layout (fun w => R.primaryScene P v (x w) hA (t w))
    (fun w => (R.primaryScene P v (x w) hA (t w)).mainWitness) T hp (width_pos v)
    ((atom_bound P).trans hs) hq (fun w => R.primary_center P v (x w) hA (t w)) ht
    (fun _ => rfl) (fun _ => Nat.le_of_succ_le (h.depth_pool (show 5 ≤ 64 by decide)))
    (fun _ => (h.sparse_ties hm R.tick).trans (pool_covers n (by decide)))
    (fun _ => (FilterPilot.ratio v A).trans_le hu)

end
end SFM.LiveProgress.Reset.Design
