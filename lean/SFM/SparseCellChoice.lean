module
public import SFM.SparseWordPool

/-!
# The evidence needed from one installed row

A row supplies the common ticket, two shift indices, the installed
anchors, and a measured price bound. Repaired rows and unchanged
rows use precisely the same interface. Uniform comparison readings
come from the paid strip lists, separately from these pilots.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse Sparse.Parity BaseField
open InternalPrice Kernels FiniteMenu FiniteMenu.Catalogue FiniteMenu.Parameters
open InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (Y : R.Plans P) (S : Sparse.Subdivision s b) {M : Global n} (hm : M.Sized)
  (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1) (hs : Fintype.card α ≤ n)
  {proj : Finset α → Addr n} {l paid : List (Addr n)}
  {pool : List (Instruction α P.Index)} (phase : Instruction α P.Index → ℝ)
  (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))

def CellChoice (pool : List (Instruction α P.Index)) :=
  ∃ (ticket : (Y j).Ticket i w) (x t : Fin (R.phaseCount j i)),
    (¬ (∀ u ∈ A.ν.support, R.bills P A Y j i w u = 0) →
      ((Y j).program i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
      ticket x t).T.acts ⊆ pool) ∧
    ∀ o ∈ A.ν.support, (Y j).acceptable i w (oracle A o) ticket ∧
      (¬ (∀ u ∈ A.ν.support, R.bills P A Y j i w u = 0) →
        (Y j).offer i w (R.prepared P j i S hc) (Sparse.reference P.layout hs) b phase
          (A.V o).f (ticket,x) t ≤ (12*sparseRate n)*R.rowBudget P A j i w o)

theorem CellChoice.blank (pool : List (Instruction α P.Index))
    (hz : ∀ u ∈ A.ν.support, R.bills P A Y j i w u = 0) :
    R.CellChoice P A Y S hc hs phase j i w pool := by
  obtain ⟨o,_⟩ := nonempty_of_sum_ne_zero (A.ν.mass.trans_ne one_ne_zero)
  obtain ⟨x,_⟩ := (Y j).exists_ticket i w (Sparse.oracle_submodular A o)
  have hpos : 0 < R.phaseCount j i := by
    unfold phaseCount stripTicks Sparse.quarter
    exact Nat.mul_pos (by positivity) (Sparse.refinement_pos d)
  let t : Fin (R.phaseCount j i) := ⟨0,hpos⟩
  refine ⟨x,t,t,fun h => (h hz).elim,fun u hu => ⟨?_,fun h => (h hz).elim⟩⟩
  unfold Sparse.Parity.Plan.acceptable
  rw [show (Y j).survey.bill (oracle A u) i w = 0 from hz u hu]
  exact mul_nonneg (mul_nonneg zero_le_two (R.sparseBands P j i).positive.le)
    ((Y j).mass_nn i w (Sparse.oracle_submodular A u) x)

abbrev Choices := ∀ j : Entries V κ n, ∀ i : R.Groups j, Rows (n^2) → Fin (R.phaseCount j i)

variable {z : Ω → Addr n → ℝ} (v : Reply A.ν z M.target paid)

include v hm in
theorem select_rows
    (hp : R.PaidStrips P Y (fun x => proj (x.biUnion P.layout.A)) l)
    (hl : l ⊆ paid)
    (ht : ∀ o ∈ A.ν.support, ∃ off, (A.V o).f = fun B => z o (proj B)-off)
    (hh : ∀ j i w, R.CellChoice P A Y S hc hs phase j i w pool) :
    ∃ (Q : Strips.Decisions A Y) (x t : R.Choices), ∀ j i,
      (∀ w, 0 < (R.windows P A Y Q j i).prob w →
        (R.sparseJob P A Y Q j i S hc hs (x j i) (t j i) w).T.acts ⊆ pool) ∧
      ∀ o ∈ A.ν.support, ∀ w, R.Winner P A Y Q j i S hc hs (x j i) (t j i) phase w o := by
  choose u x t installed useful using hh
  obtain ⟨o,ho⟩ := nonempty_of_sum_ne_zero (A.ν.mass.trans_ne one_ne_zero)
  have ht' : ∀ o ∈ A.ν.support, ∃ off, oracle A o =
      fun B => z o (proj (B.biUnion P.layout.A))-off := by
    intro p h
    obtain ⟨off,he⟩ := ht p h
    exact ⟨off,by rw [oracle,he]; rfl⟩
  let Q : Strips.Decisions A Y := fun j =>
    ⟨o,ho,u j,fun i w => (useful j i w o ho).1,
      fun _ h i w => R.same P A Y hm v hp hl ht' j i w (u j i w) ho h⟩
  refine ⟨Q,x,t,fun j i => ⟨?_,fun p h w => (useful j i w p h).2⟩⟩
  intro w hp'
  apply installed j i w
  intro hz
  change 0 < (Q j).prob i w at hp'
  change ∀ u ∈ A.ν.support, (Y j).survey.bill (oracle A u) i w = 0 at hz
  rw [Sparse.Parity.Plan.Decision.prob,ite_eq_left hz] at hp'
  exact (lt_irrefl _ hp')

end
end SFM.LiveProgress.Reset.Design

