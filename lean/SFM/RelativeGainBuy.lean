module

public import SFM.RelativeGainPatch

/-!
# Purchasing low-slot addresses from a station

Changed low bundles are rebuilt. Of the others only addresses exposed
by the change of watch are queried. Both parts use at most one sixteenth
of the corresponding local charge.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)

namespace LowBook
variable (D : LowBook G ι) (X : ι → SetAt n)
local notation "A₀" => f.registers.visit u.data.past.time (u.rows hu) E
local notation "W₀" => R.center.anchor.old
local notation "P₀" => R.picture
local notation "X₀" => target π
local notation "I₀" => f.registers.installed (target π) b u.data.past.time (u.rows hu) E
local notation "p₀" => f.registers.price (target π) b u.data.past.time (u.rows hu) E
local notation "old₀" => MemoryAt.prior (target π) b f.registers.latest
local notation "Q₀" => MemoryAt.purchase (A₀) (target π) b f.registers.latest (D R.picture)

def orders := (Q₀ ∪ patch R D).toList

theorem cost (hd : D.Bounds) (hp : (D.part (target π) T C).paid u b E f) :
    ((orders R D).length : ℝ) ≤ 1/16 * Station.budget π u hu b E f := by
  have hc : 0 ≤ Refresh.reserved f := by
    rw [Refresh.reserved]
    split
    · exact mul_nonneg (mul_nonneg (by norm_num) (s.nn _)) (s.nn _)
    · exact le_rfl
  rw [orders,length_toList]
  refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
  rw [Nat.cast_add]
  refine (add_le_add ((A₀).price X₀ b f.registers.latest (D P₀) (hd.new P₀))
      (patch_cost R D hd hp)).trans ?_
  rw [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc) (by norm_num)

theorem fills {v : Desk T G ι C} (hd : D.Bounds)
    (hp : u.paid ⊆ v.paid) (hr : orders R D ⊆ v.paid) :
    (D.part (target π) T C).paid v b E R.nextFile := by
  have h : Q₀ ∪ patch R D ⊆ v.paid.toFinset :=
    fun _ ha => List.mem_toFinset.mpr (hr (mem_toList.mpr ha))
  obtain ⟨hn,hp'⟩ := union_subset_iff.mp h
  apply (now R D).mpr
  refine (A₀).complete X₀ b f.registers.latest (D P₀) (hd.new P₀) ?_ hn
  intro w hl he hne x hx
  by_cases h₀ : x ∈ u.paid.toFinset
  · exact List.mem_toFinset.mpr (hp (List.mem_toFinset.mp h₀))
  · exact hp' (mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hl,he,hne⟩,
      mem_sdiff.mpr ⟨hx,h₀⟩⟩)

theorem buy (hd : D.Bounds) (hp : (D.part (target π) T C).paid u b E f) :
    R.Buys (D.part (target π) T C) (1/16) :=
  ⟨orders R D,cost R D hd hp,fun hu hr _ => fills R D hd hu hr⟩

end LowBook
end
end SFM.Prior.Control
