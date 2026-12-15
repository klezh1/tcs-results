module

public import SFM.PriorSupplement

/-!
# Removing the comparison lottery from the physical policy

A bad comparison word affects the guard only for retained rows.
Fix it by averaging in each sign cell. The words need neither an
extra common random string nor any knowledge of the actual input
beyond the paid signs. The discarded mass is measured before all
other tests on the current visit.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}

variable {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
    {E E' : Epoch g ι} {f d : File s G ι C g} {B : Type} [Fintype B]
    {u v : Desk T G ι C} {hu : u.positive} {hn : 2 ≤ n}

variable {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}

namespace Station
variable {R : Station L M π hn t u hu b E f K}
    {A : Part T G ι C} {l : List (SetAt n)}

local notation "signal" => seen M π (l ++ u.paid)
local notation "cap₀" => (1/4) * budget π u hu b E f
local notation "law₀" => u.rows hu
local notation "alarm₀" => failure n / 2

theorem Supplement.at_reply (H : R.Supplement A l) (r : Reply M.I) :
    ∃ (a : List (SetAt n)) (bad : ι → Prop),
      (a.length : ℝ) ≤ cap₀ ∧
      Select.risk (law₀) (Select.cell (signal) r) bad ≤
        ∑ i ∈ Select.cell (signal) r, (law₀).p i * (alarm₀) ∧
      ((∃ i, 0 < u.weight i ∧ (signal) i = r) → R.supportsExtra A l r a bad) := by
  by_cases hp : ∃ i, 0 < u.weight i ∧ (signal) i = r
  · obtain ⟨X,μ,B,F,hb,hf⟩ := H r hp
    let D := fun x i => E.keep i ∧ B x i
    have h (i) (hi : i ∈ Select.cell (signal) r) (hz : 0 < (law₀).p i) :
        μ.mean (fun x => @ite ℝ (D x i) (Classical.propDecidable _) 1 0) ≤ alarm₀ := by
      by_cases hk : E.keep i
      · simpa only [D,hk,true_and] using hb i ((u.support hu i).mp hz) hk (Select.same hi)
      · simp only [D,hk,false_and,ite_false,SlabSlack.Law.mean_const]
        unfold failure
        positivity
    obtain ⟨x,hx,he⟩ := Select.pick (law₀) _ μ D (alarm₀) h
    have hs := hf x hx
    refine ⟨F x,D x,hs.1,he,fun _ => ⟨hs.1,?_⟩⟩
    intro v hv hs' hl ha hu' hh
    exact hs.2 v hv hs' hl ha hu' (fun i hi hk =>
      ⟨(hh i hi hk).1,fun hb' => (hh i hi hk).2 ⟨hk,hb'⟩⟩)
  · refine ⟨[],fun _ => False,?_,?_,fun h => (hp h).elim⟩
    · simp only [List.length_nil,Nat.cast_zero]
      exact mul_nonneg (by norm_num) (budget_nonneg _ _ _ _ _ _)
    · simp only [Select.risk,ite_false,mul_zero,sum_const_zero]
      exact sum_nonneg fun i _ => mul_nonneg ((law₀).nonneg i) (by unfold failure; positivity)

theorem Supplement.select (H : R.Supplement A l) :
    ∃ (more : Reply M.I → List (SetAt n)) (bad : ι → Prop),
      (∀ r, ((more r).length : ℝ) ≤ cap₀) ∧
      (∑ i, (law₀).p i * (if bad i then 1 else 0)) ≤ alarm₀ ∧
      (∀ r, (∃ i, 0 < u.weight i ∧ (signal) i = r) →
        ∃ D, R.supportsExtra A l r (more r) D ∧ ∀ i, (signal) i = r → (D i ↔ bad i)) := by
  choose more mask hm hb ht using H.at_reply
  refine ⟨more,fun i => mask ((signal) i) i,hm,Select.whole (law₀) (signal) _ mask hb,?_⟩
  exact fun r hr => ⟨mask r,ht r hr,fun i he => by simp only [he]⟩

end Station
end
end SFM.Prior.Control
