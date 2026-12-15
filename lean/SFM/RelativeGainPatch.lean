module

public import SFM.RelativeGainLow
public import SFM.EpochCountsReady

/-!
# Repairs of low bundles on a change of watch

A bundle that has the same nonempty label set has a previous receipt.
When the watch changes, the only additional orders required for this
bundle are the newly touched addresses. With no reset this difference
is empty. The sum is over slots, without a factor for the bundle size.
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
private theorem gap_factor (s : Scale) {i j : ℤ} (h : i < j) :
    s.p i ≤ 1/16 * s.p j := by
  linarith only [s.step_le h,s.nn i]

theorem repair (hd : D.Bounds) (hp : (D.part (target π) T C).paid u b E f)
    (w : MemoryAt.Position G g) (hl : G.radius w.1 ≤ s.p (-960000))
    (he : (A₀).piece X₀ b w = (old₀) w) (hn : (A₀).piece X₀ b w ≠ ∅) :
    ((D P₀ w \ u.paid.toFinset).card : ℝ) ≤ s.p 24277600 * p₀ := by
  have h : f.registers.latest ≠ none := fun h => hn (he.trans (by rw [h]; rfl))
  obtain ⟨Y,hY⟩ := Option.ne_none_iff_exists'.mp h
  have he' : Y.piece X₀ b w = (A₀).piece X₀ b w := by
    rw [hY] at he
    exact he.symm
  rw [Registers.price]
  split
  · obtain ⟨W,hW⟩ := Option.ne_none_iff_exists'.mp (mt R.work.ready.empty.mpr h)
    obtain ⟨P,hP⟩ := hp _ _ hW hY
    have hv := R.work.ready.recent Y hY
    rw [mul_one]
    exact (Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff Subset.rfl (hP w hl)))).trans
      (hd.repair P R.picture hv.2.1 (P.advance R.picture hv.2.2.2) w hl he')
  · next hr =>
    obtain ⟨P,hP⟩ := hp _ _ (R.center.anchor.quiet hr) hY
    rw [← hd.same P R.picture w hl he',sdiff_eq_empty_iff_subset.mpr (hP w hl),
      card_empty,Nat.cast_zero,mul_zero]

def unchanged (w : MemoryAt.Position G g) :=
    G.radius w.1 ≤ s.p (-960000) ∧ (A₀).piece X₀ b w = (old₀) w ∧ (A₀).piece X₀ b w ≠ ∅

def patch :=
  (univ.filter (unchanged (π := π) (b := b) (E := E) (f := f) (hu := hu))).biUnion
    (fun w => D P₀ w \ u.paid.toFinset)

theorem patch_cost (hd : D.Bounds) (hp : (D.part (target π) T C).paid u b E f) :
    ((patch R D).card : ℝ) ≤ 1/16 * (s.p 1 * s.p 24277718 * p₀) := by
  have h₀ : 0 ≤ p₀ := by rw [Registers.price]; split <;> norm_num
  have hs := EpochCounts.slots_le (D := G) hn R.picture.birth.card R.picture.birth.poly
  let V := univ.filter (unchanged (π := π) (b := b) (E := E) (f := f) (hu := hu))
  have hV : (V.card:ℝ) ≤ s.p 2 := (Nat.cast_le.mpr (card_le_univ _)).trans hs
  unfold patch
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine le_trans (b := ∑ _ ∈ V, s.p 24277600 * p₀) (sum_le_sum fun w hw => ?_) ?_
  · obtain ⟨hl,he,hne⟩ := (mem_filter.mp hw).2
    exact repair R D hd hp w hl he hne
  · rw [sum_const,nsmul_eq_mul,← mul_assoc,← mul_assoc]
    refine mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hV (s.nn 24277600)).trans ?_) h₀
    rw [s.mul,s.mul]
    exact gap_factor s (by decide)

end LowBook
end
end SFM.Prior.Control
