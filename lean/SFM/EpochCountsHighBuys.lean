module

public import SFM.EpochCountsHigh
public import SFM.EpochCountsHighSize
public import SFM.PriorPurchase

/-!
# Rebuilding high strips exactly on reset visits

New low slots can be installed without purchasing any high record.
A reset, even the first, covers a complete new shelf of high slots.
-/

@[expose] public section
namespace SFM.Prior.Control.High
open Finset Budget RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u v : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K) (h : Large s n)

def Stable (G : Grid s n) (ι : Type) [Fintype ι] (h : Large s n) :=
  ∀ {g : Ground n} {X : ι → SetAt n} {b : ℕ} {A W Y : MemoryAt s G ι g}
    (P : MemoryAt.View X b Y W) (Q : MemoryAt.View X b A W)
    (w : MemoryAt.Position G g), s.p (-960000) < G.radius w.1 →
    Y.piece X b w = A.piece X b w → P.slot h w = Q.slot h w

local notation "r₀" => f.registers.reset (target π) b u.data.past.time (u.rows hu) E

def orders := if r₀ then (R.picture.allHigh h).toList else []

theorem cost : ((orders R h).length : ℝ) ≤ 1/16 * Station.budget π u hu b E f := by
  unfold orders
  split
  · next hr =>
    rw [length_toList]
    apply (R.picture.high_price h).trans
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hc : 0 ≤ Refresh.reserved f := by
      rw [Refresh.reserved]
      split
      · exact mul_nonneg (mul_nonneg (by norm_num) (s.nn _)) (s.nn _)
      · exact le_rfl
    obtain ⟨z,hz⟩ := f.registers.integer (target π) b u.data.past.time (u.rows hu) E
    rw [Station.budget,Refresh.fee,hz,Registers.price,ite_eq_left hr,mul_one]
    exact (le_add_of_nonneg_left (mul_nonneg (s.nn _) (Nat.cast_nonneg _))).trans
      (le_add_of_nonneg_right hc)
  · rw [List.length_nil,Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Station.budget_nonneg _ _ _ _ _ _)

theorem fills (hs : Stable G ι h) (hp : (part G h π T C).paid u b E f)
    (hl : u.paid ⊆ v.paid) (hr : orders R h ⊆ v.paid) :
    (part G h π T C).paid v b E R.nextFile := by
  apply (now R h).mpr
  intro w hw
  by_cases he : r₀
  · rw [orders,ite_eq_left he] at hr
    exact fun _ hx => List.mem_toFinset.mpr (hr (mem_toList.mpr
      (mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩,hx⟩)))
  · have hv := R.center.anchor.quiet he
    have hm : f.registers.latest ≠ none :=
      fun h' => by cases hv.symm.trans (R.work.ready.empty.mp h')
    obtain ⟨Y,hY⟩ := Option.ne_none_iff_exists'.mp hm
    obtain ⟨P,hP⟩ := hp _ _ hv hY
    rw [← hs P R.picture w hw (P.kept_high R.picture w hw)]
    exact (hP w hw).trans (fun _ hx => List.mem_toFinset.mpr (hl (List.mem_toFinset.mp hx)))

theorem buys (hs : Stable G ι h) (hp : (part G h π T C).paid u b E f) :
    R.Buys (part G h π T C) (1/16) :=
  ⟨orders R h,cost R h,fun hl hr _ => fills R h hs hp hl hr⟩

end
end SFM.Prior.Control.High
