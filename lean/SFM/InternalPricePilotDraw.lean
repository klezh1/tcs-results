module

public import SFM.InternalPricePilotCost

/-!
# A sampled pilot pass returns the exact physical site

Sampling a pair of labels from the entire binary cut costs logarithmic
depth. Their two strict prefixes recover the physical predecessor set.
Discarding pairs not inverted within one parent, and rejecting invalid
addresses, then reproduces the weighted law of the deterministic path.
The mass identity also holds on zero-volume cuts.
-/

@[expose] public section
namespace SFM.InternalPrice.PilotRoute
open Finset Interleave PriceTransport SampleGrid
open scoped Classical
noncomputable section

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
  (A : ι → Finset α) (P : Finset α) (ws : List (List ι)) (m : ι → Bool)

def locate (i j : ι) : Key α ι :=
  (P ∪ before A (Pass.front ws m) i ∪ before A (Pass.back ws m) j, j, i)

def select : Option (ι × ι) → Option (Key α ι)
  | none => none
  | some (i,j) =>
    let k := locate A P ws m i j
    if Pass.takeCell ws i j ∧ Legal A k then some k else none

variable (f : Finset α → ℝ) (g : Option (Key α ι) → ℝ)

def credit (l : List (Key α ι)) :=
  fee (fun k => amount A f k * (g (some k) - g none)) l

omit [DecidableEq ι] in
theorem credit_append (a b : List (Key α ι)) :
    credit A f g (a ++ b) = credit A f g a + credit A f g b :=
  fee_append _ _ _

theorem selected_cell (i j : ι) :
    let Q := (locate A P ws m i j).1
    cell A f Q i j * (g (select A P ws m (some (i,j))) - g none) =
      within (fun R a b => amount A f (R,b,a) * (g (some (R,b,a)) - g none)) ws Q i j := by
  dsimp only
  rw [Pass.within_eq, amount_eq]
  by_cases h : Pass.takeCell ws i j <;>
    by_cases he : Legal A (P ∪ before A (Pass.front ws m) i ∪ before A (Pass.back ws m) j,j,i) <;>
      simp only [select, locate, h, he, true_and, false_and, ↓reduceIte, sub_self,
        zero_mul, mul_zero]

variable [Fintype ι]

theorem select_law (h : ws.flatten.Nodup)
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hf : IsSubmodular f) :
    Pass.volume A P ws m f *
        (Program.mean f (g ∘ select A P ws m) (Pass.program A P ws m) - g none) =
      credit A f g (phase A m P ws) := by
  let t := Pass.program A P ws m
  have he : Program.mean f (g ∘ select A P ws m) t - g none =
      Program.mean f (fun z => g (select A P ws m z) - g none) t := by
    rw [← law_mean, ← law_mean]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, law_sum, one_mul, Function.comp_apply]
  rw [he, credit, fee_phase _ A P m h]
  unfold Pass.volume
  dsimp only [t, Pass.program]
  rw [sample_scaled _ _ hf _ (Pass.disjoint A ws m ha)]
  unfold grid
  refine scan_congr_before A (h.filter m) P ?_
  intro i _
  refine scan_congr_before A (h.filter (fun j => !m j)) _ ?_
  intro j _
  exact selected_cell A P ws m f g i j

omit [Fintype ι] [DecidableEq ι] in
theorem credit_back (l : List (Key α ι)) :
    credit A f g (backwards l) = credit A f (g ∘ Option.map flip) l := by
  rw [credit, fee_back, credit]
  apply congrArg (fun a => fee a l)
  funext k
  simp [Function.comp, amount, amount_flip]

end
end SFM.InternalPrice.PilotRoute
