module

public import SFM.InternalPricePadding

/-!
# Change of a scan under the whole set of activations

For an arbitrary prefix-dependent statistic, the same collection of
installed ledgers accounts for each change. The set of active windows
determines which changes to use. List multiplicities of the installed
instructions are preserved.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Slab SlabSlack Interleave InternalPrice LiveProgress SampleGrid
open scoped Classical
noncomputable section

variable {α ι W : Type} [DecidableEq α] [DecidableEq W]
  (A : ι → Finset α) (F : Finset α → ι → ℝ)
  (u v : W → List ι) (a : W → List (Instruction α ι))
  (mask : W → Bool) (l : List W)

theorem scan_activated (P : Finset α) (hl : l.Nodup)
    (hd : ∀ w ∈ l, Ledger A (P ∪ Pieces.start A u l w) (u w) (v w) (a w)) :
    scan A F P (applied u v l mask) - scan A F P (l.flatMap u) =
      ∑ w ∈ l.toFinset, if mask w then ((a w).map fun I => I.diff A F).sum else 0 := by
  induction l generalizing P with
  | nil => simp [applied]
  | cons w l ih =>
    obtain ⟨hw,hl⟩ := List.nodup_cons.mp hl
    have ht := ih (P ∪ cover A (u w)) hl (by
      intro z hz
      have hn : w ≠ z := by rintro rfl; exact hw hz
      simpa only [Pieces.start,before,hn,↓reduceIte,union_assoc] using
        hd z (List.mem_cons_of_mem _ hz))
    have hh := hd w List.mem_cons_self
    simp only [Pieces.start,before,↓reduceIte,union_empty] at hh
    rw [List.toFinset_cons,sum_insert (mt List.mem_toFinset.mp hw),← ht,hh.difference F]
    change scan A F P ((if mask w then v w else u w) ++ applied u v l mask)
      - scan A F P (u w ++ l.flatMap u) = _
    cases h : mask w <;>
      simp only [Bool.false_eq_true,↓reduceIte,scan_append,
        ← PriceTransport.Path.cover_perm A hh.perm] <;> ring

namespace Execution
variable {σ β Ω : Type} [Fintype α] [Fintype ι] [Fintype σ] [Fintype W]
  [DecidableEq ι] [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}
  {s : Budget.Scale} {V : Frame D r t Ω} (H : Execution V s W)

theorem scan_change (o : Ω) :
    H.plan.μ.mean (fun b => scan D.A F ∅ (H.plan.order o b) - scan D.A F ∅ D.order) =
      ∑ w, H.p w * ((H.acts o w).map fun I => I.diff D.A F).sum := by
  refine Eq.trans ?_ (activation_sum H.plan.μ H.p (activation_marginal H.p H.valid)
    (fun w => ((H.acts o w).map fun I => I.diff D.A F).sum))
  refine congrArg H.plan.μ.mean ?_
  funext b
  have he := scan_activated D.A F (H.old o) (H.newOrder o) (H.acts o) b H.order ∅ H.nodup
    (fun w _ => by rw [empty_union]; exact H.ledger o w)
  rw [H.origin o,H.full] at he
  exact he

end Execution
end
end SFM.BaseField
