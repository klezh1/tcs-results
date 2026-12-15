module

public import SFM.MeasuredSample

/-!
# Cell events and atom refinement in a single observation model

The policy for the first grid can be followed by a second grid on the
selected atoms. The second policy starts at the actual paid history.
The law on answers is that of the full expanded grid, even when some
atoms are empty. The proof is conditional only on the input table and
launch history, never on retaining the sample afterwards.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset Kernels Interleave PolicyTrace FiniteMenu.Simulation
open scoped Classical
noncomputable section

variable {α ι κ : Type} [DecidableEq α] [Fintype α] [DecidableEq ι]
    {F : Finset (Form (Finset α))} (A : ι → Finset α)
    (hF : rectForms α ⊆ F)

/-- Individual cells have their strict-prefix probability on the actual
trial distribution. At zero volume the right-hand side is also zero. -/
theorem trial_cell (P : Finset α) {a b c d : List ι} (i j : ι)
    (hu : (a ++ i :: b).Nodup) (hv : (c ++ j :: d).Nodup)
    (hd : Disjoint (cover A (a ++ i :: b)) (cover A (c ++ j :: d)))
    (h : List (Finset α)) (valid : (Finset α → ℝ) → Option (ι × ι) → Prop)
    (x : {f : Finset α → ℝ // IsSubmodular f}) :
    (trial (experiment (FiniteMenu.menu F) IsSubmodular valid) x
      (sample A hF P (a ++ i :: b) (c ++ j :: d) h)).mean
        (fun z => if z.answer = some (i,j) then 1 else 0) =
      cell A x.val (P ∪ cover A a ∪ cover A c) i j /
        mass x.val P (cover A (a ++ i :: b)) (cover A (c ++ j :: d)) := by
  let g : Option (ι × ι) → ℝ := fun o => if o = some (i,j) then 1 else 0
  exact (trial_payoff _ _ _ x _ g).trans ((sample_eq A hF g x.property P hd h).trans
    (SampleGrid.sample_cell A x.property P i j hu hv hd))

variable (B : κ → Finset α) (pieces : ι → List κ) {d : ℕ}

/-- The membership check bounds costs also on impossible continuations. -/
def refineCell (P : Finset α) (u v : List ι)
    (hs : ∀ i ∈ u, ∀ j ∈ v, SampleGrid.depth (pieces i) (pieces j) ≤ d)
    (h : List (Finset α)) : Option (ι × ι) → CellTree F κ h (4 * d + 4) d
  | none => .output none
  | some (i, j) =>
    if hij : i ∈ u ∧ j ∈ v then
      widen (sample B hF (P ∪ SampleGrid.before A u i ∪ SampleGrid.before A v j)
        (pieces i) (pieces j) h)
        (by have := hs i hij.1 j hij.2; omega) (hs i hij.1 j hij.2)
    else .output none

/-- Only the grid selected on the first trajectory is expanded. -/
def refineSample (P : Finset α) (u v : List ι)
    (hs : ∀ i ∈ u, ∀ j ∈ v, SampleGrid.depth (pieces i) (pieces j) ≤ d)
    (h : List (Finset α)) :
    CellTree F κ h (4 * (SampleGrid.depth u v + d) + 8) (SampleGrid.depth u v + d) :=
  widen (bind (sample A hF P u v h) (fun l => refineCell A hF B pieces P u v hs (addresses h l)))
    (by omega) (by omega)

theorem refineCell_eq (hp : ∀ i, cover B (pieces i) = A i)
    {f : Finset α → ℝ} (hf : IsSubmodular f) (g : Option (κ × κ) → ℝ)
    (P : Finset α) {u v : List ι}
    (hd : Disjoint (cover A u) (cover A v))
    (hs : ∀ i ∈ u, ∀ j ∈ v, SampleGrid.depth (pieces i) (pieces j) ≤ d)
    (h : List (Finset α)) (z : Option (ι × ι)) :
    payoff (FiniteMenu.menu F) f g (refineCell A hF B pieces P u v hs h z) =
      SampleGrid.Program.mean f g (SampleGrid.refineCell A B pieces P u v z) := by
  rcases z with _ | ⟨i,j⟩
  · rfl
  by_cases hij : i ∈ u ∧ j ∈ v
  · have hdij : Disjoint (cover B (pieces i)) (cover B (pieces j)) := by
      rw [hp, hp]
      exact hd.mono (atom_subset_cover A hij.1) (atom_subset_cover A hij.2)
    rw [refineCell, dite_eq_left hij, payoff_widen, SampleGrid.refineCell, ite_eq_left hij]
    exact sample_eq B hF g hf _ hdij h
  · rw [refineCell, dite_eq_right hij, SampleGrid.refineCell, ite_eq_right hij]
    rfl

/-- Refinement and direct sampling of all pieces have the same output law.
No statement equating their transcripts is needed. -/
theorem refine_law (hp : ∀ i, cover B (pieces i) = A i)
    {f : Finset α → ℝ} (hf : IsSubmodular f) (g : Option (κ × κ) → ℝ)
    (P : Finset α) {u v : List ι} (hu : u.Nodup) (hv : v.Nodup)
    (hd : Disjoint (cover A u) (cover A v))
    (hs : ∀ i ∈ u, ∀ j ∈ v, SampleGrid.depth (pieces i) (pieces j) ≤ d)
    (h : List (Finset α)) :
    payoff (FiniteMenu.menu F) f g (refineSample A hF B pieces P u v hs h) =
      payoff (FiniteMenu.menu F) f g (sample B hF P (u.flatMap pieces) (v.flatMap pieces) h) := by
  have hd' : Disjoint (cover B (u.flatMap pieces)) (cover B (v.flatMap pieces)) := by
    rw [SampleGrid.cover_flatMap A B pieces hp, SampleGrid.cover_flatMap A B pieces hp]
    exact hd
  rw [sample_eq B hF g hf P hd' h,
    ← SampleGrid.refineSample_law A B pieces hp hf g P hu hv hd,
    SampleGrid.refineSample, SampleGrid.Program.mean_bind, refineSample, payoff_widen,
    payoff_bind _ _ _ _ _ _ (fun l => refineCell_eq A hF B pieces hp hf g P hd hs (addresses h l)),
    sample_eq A hF _ hf P hd h]

end
end SFM.MeasuredSample
