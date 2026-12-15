module

public import SFM.InformationCostBoardPaid

/-!
# Paying for all losses on the public controller

All births can be processed, including those whose first attempted
plan hits a budget stop. The local prior checks and physical erasure
accounting produce a single family of attempts on the complete law.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset RestrictionAudit InformationCost Movement Information
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}
    {Ω Code A R Y B τ : Type} {S : List (SetAt n) → Type}
    [Fintype ι] [Fintype B]
    {P : Kernels.Problem Ω Code (SetAt n) A R Y S}
    {M : Macro ι (SetAt n) R Y B (Board T ι H) τ S}
    {π : Kernels.Law Ω ι} {I : ℕ → Node T ι H → Prop}
    {leaving : Node T ι H → Prop}

open Budget FilterEpoch FilterSweep RelativeGain Resample EpochCounts
open FilterTail FiniteMenu

variable [Fintype R] {L : Type} [Fintype L]
    {X : L → ι → Bool} {c : Bool → L} {s : Scale}
    {quiet sweeping : Node T ι H → Prop} {forecast : Node T ι H → ι → Prop}
    {f : ι → SetAt n → ℝ} {F : Finset (Kernels.Form (SetAt n))} {b : ℝ}

namespace Ordered
variable (V : Ordered P M π I leaving)
include V

theorem starts (hg : Guarded X s I c) (hr : Steady P M π leaving X sweeping)
    (hq : (source T ι H).quiet_at T enabled quiet forecast f X F s n b I)
    (hp : Paid P M π leaving X s quiet sweeping forecast) :
    let K := clock P M π leaving
    let D := source T ι H
    Starts (K.entry T) (K.begun T) (fun w => f w.1) (RelativeGain.bits Prod.fst X) c
      (D.log P M π (blank T ι H)).erase F s n T b := by
  let K := clock P M π leaving
  let D := source T ι H
  let z := blank T ι H
  refine ⟨fun e _ _ h => K.begun_known T e h, ?_, ?_⟩
  · intro e a _ he
    exact D.started P M π z T enabled (close leaving) enabled_of_excluded e a he
  intro e a ha hb
  obtain ⟨r,g,v,hs,_⟩ := V.begun e ha hb
  have ht := V.before v (by simp [enabled,hs])
  have hi := v.invariant V.initial V.maintains
  obtain ⟨hpass,hfloor⟩ := hg _ ht r hi v.positive g hs
  have W := hr.legal v hs hfloor
  obtain ⟨merges,hm⟩ := hp e a r v g hs W
  refine .inr ⟨hm.attempt (v.passed D V.stores X c s n hpass)
    (D.first P M π z T enabled quiet e)
    (D.first_after P M π z T enabled (close leaving) quiet e)
    (D.first_bound P M π z T enabled quiet e) ?_⟩
  intro x _ hx
  exact D.first_test P M π z T enabled quiet forecast e f X F s n b I V.stores
    V.initial V.maintains hq x hx

theorem feedback {C : ℕ}
    (bounds : Bounds s L n C (horizon L T))
    (hf : Local.family (Fin n) (Fin (slabSize s)) ⊆ F)
    (hsub : ∀ i, IsSubmodular (f i)) (hb : 0 < b)
    (hg : Guarded X s I c) (hr : Steady P M π leaving X sweeping)
    (hq : (source T ι H).quiet_at T enabled quiet forecast f X F s n b I)
    (hp : Paid P M π leaving X s quiet sweeping forecast)
    (hstarts : (∑ e, prob (histories P M π).μ.p ((clock P M π leaving).begun T e)) ≤
      s.p 1 * (s.p 32000024 + s.p 31360000 * M.erased P π (blank T ι H) T (source T ι H))) :
    Feedback s (∑ e, prob (histories P M π).μ.p ((clock P M π leaving).begun T e))
      (M.erased P π (blank T ι H) T (source T ι H)) :=
  FilterEpoch.cycle _ _ bounds hf (fun a => hsub a.1) hb (V.starts hg hr hq hp) hstarts

end Ordered

end
end SFM.Prior.Control
