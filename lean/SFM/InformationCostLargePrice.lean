module
public import SFM.InformationCostLargePool
public import SFM.InformationCostLargeBase
public import SFM.InternalPriceInstallScene

/-!
# Coordinate installation at the joint allowance

Both the primary and secondary lists of coordinates, the dyadic
depths, and the number of scene windows fit the allowance used by
the physical price installation proof.
-/

@[expose] public section
namespace SFM.InformationCost
open Budget FiniteMenu Repair
open scoped Classical
noncomputable section

variable {s : Scale} {n : ℕ}

namespace Large
variable (h : Large s n)
include h

theorem reserve_price : InternalPrice.Install.Reserve s n (pool n) :=
  ⟨h.actual,pool_levels _,h.reserve⟩

theorem window_pool {d : ℕ} (hd : Dyadic.Good s d) : window n d ≤ pool n :=
  (h.windows hd).trans (pool_covers _ (by decide))

theorem primary_pool {m d : ℕ} (hm : m ≤ n+2) (hd : Dyadic.Good s d) :
    Fintype.card (BaseField.PrimarySlot m d) ≤ pool n :=
  (h.core hm hd).trans (pool_covers _ (by decide))

theorem slots_pool {m : ℕ} (hm : m ≤ n+2) : Fintype.card (Sparse.Slot m) ≤ pool n :=
  (h.slots hm).trans (pool_covers _ (by decide))

theorem depth_pool {a : ℕ} (ha : a ≤ 64) : Nat.clog 2 (n^a) + 1 ≤ pool n :=
  (h.clog ha).trans (pool_overhead n)

end Large
end
end SFM.InformationCost
