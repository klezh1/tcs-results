module
public import SFM.SparseFreshBatch
public import SFM.SparsePublicChoice

/-!
# Common readings on the final support

Previously purchased strip addresses remain in the final paid list.
The same signs therefore decide the acceptance and dyadic activation
of every candidate selected by a public row minimum.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse Sparse.Parity BaseField Widths
open Kernels FiniteMenu FiniteMenu.Catalogue FiniteMenu.Parameters
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (Y : R.Plans P) {M : Global n} (hm : M.Sized)
  {proj : Finset P.Index → Addr n} {l paid : List (Addr n)}
  {z : Ω → Addr n → ℝ} (v : Reply A.ν z M.target paid)

include hm v in
theorem same (hp : R.PaidStrips P Y proj l) (hl : l ⊆ paid)
    (ht : ∀ o ∈ A.ν.support, ∃ off, oracle A o = fun B => z o (proj B)-off)
    (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2)) (x : (Y j).Ticket i w)
    {o u : Ω} (ho : o ∈ A.ν.support) (hu : u ∈ A.ν.support) :
    (Y j).Same i w (oracle A o) (oracle A u) x := by
  by_cases hw : w ∈ occupied (activeSet (H.G.outside j.1) (lift P))
      P.layout.q (R.height j i) (n^2) i.2
  · have hp' : (Y j).addresses i w proj ⊆ paid.toFinset := by
      intro a ha
      exact List.mem_toFinset.mpr (hl (List.mem_toFinset.mp (hp j i w hw ha)))
    obtain ⟨hc,hd⟩ := R.ticks_bound P M hm j i
    change 4 * Sparse.quarter (R.sheets.depth j.1 + j.2.1) i.1 ≤ M.bound at hc
    obtain ⟨b,z'⟩ := (Y j).payment i w proj (M.profiles le_rfl le_rfl)
      (by omega) (by omega) hp' ht
    exact (Y j).reply_same i w v
      (M.trials (M.measured_sums.trans M.sums_in) (empty_subset _) le_rfl)
      hd b (z' x) ho hu
  · exact (Y j).same_blank i w (oracle_submodular A o) (oracle_submodular A u) hw x

end
end SFM.LiveProgress.Reset.Design

