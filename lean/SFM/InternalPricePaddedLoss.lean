module

public import SFM.InternalPricePadding
public import SFM.InternalPriceLinearLoss

/-!
# Local order loss is independent of the unaffected padding

Each ledger changes the weighted scan at its original predecessor.
Summing the label changes of its physical swaps therefore gives
precisely the local score drop charged to this window.
-/

@[expose] public section
namespace SFM.BaseField.Padding
open Finset Slab SlabSlack Interleave InternalPrice LiveProgress
open scoped Classical
noncomputable section

variable {α ι W σ β Ω : Type}
  [Fintype ι] [DecidableEq α] [LinearOrder β]
  (A : ι → Finset α) (r : α ↪ β) {f : Finset α → ℝ}
  (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hf : IsSubmodular f)

include ha hf
theorem weighted_step (q : ι → ℝ) (P : Finset α) (j : ι) :
    ∑ i, q i * ∑ x ∈ A i, onAtom r f P (A j) x = price A f q P j := by
  rw [sum_eq_single j]
  · rw [atomBase_total r hf P (A j) (fun x => onAtom_of_mem _ _ _ _ x.property)]
    exact mul_comm _ _
  · intro i _ hne
    rw [sum_eq_zero,mul_zero]
    exact fun x hx => onAtom_of_notMem _ _ _ _ (disjoint_left.mp (ha i j hne) hx)
  · exact fun h => (h (mem_univ _)).elim

theorem weighted_scan (q : ι → ℝ) (P : Finset α) (l : List ι) :
    ∑ i, q i * ∑ x ∈ A i, scan A (fun Q j => onAtom r f Q (A j) x) P l =
      scan A (price A f q) P l := by
  induction l generalizing P with
  | nil => simp [scan]
  | cons j l ih =>
    simp only [scan,sum_add_distrib,mul_add,weighted_step A r ha hf q P,ih]

omit ha hf

variable [Fintype α] [Fintype σ] [Fintype W] [DecidableEq ι] [DecidableEq W]
  {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι} {s : Budget.Scale}
  {E : W → List ι} {P : W → Finset α}
  (U : Padding D.A E P D.order) (V : Frame D r t Ω)
  (H : Booked D.A E P s)

theorem path_loss (o : Ω) (w : W) :
    (U.execute V H).plan.pathLoss o ((U.execute V H).plan.path o w) =
      scan D.A (price D.A (V.V o).f D.q) (P w) (E w) -
        scan D.A (price D.A (V.V o).f D.q) (P w) (H.newOrder w) := by
  have ha := (Competitor.partition_of_perm D (.refl _)).separate
  have hp : ∃ l, cover D.A l = P w := by
    obtain ⟨u,hu⟩ := Pieces.start_exists D.A (padded U.pre E U.post) U.ls w
    exact ⟨u ++ U.pre w,by rw [U.at_start,cover_append,hu]⟩
  have hc := (H.ledger w).changes ha (H.usable w) (H.support w) hp r (V.V o).f
  change -∑ i, D.q i * ∑ x ∈ D.A i, ∑ k,
    visits (paths D.A (H.phase w) (H.acts w)) k * (PilotRoute.site D.A k).change r (V.V o).f x = _
  simp only [hc,sum_sub_distrib,mul_sub,weighted_scan D.A r ha (V.V o).submodular,neg_sub]

end
end SFM.BaseField.Padding
