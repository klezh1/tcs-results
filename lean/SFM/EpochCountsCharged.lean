module

public import SFM.EpochCountsRowLoad

/-!
# Always charging windows above the last live position

This counts the actual rounded positions on the new ground, using the
same test that leaves the remaining rows available for reuse.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Watch
open Finset Budget RestrictionAudit Repair Repair.Dyadic BaseField InformationCost
open Sparse.Parity FilterPilot
open scoped Classical
noncomputable section

variable {L Ω α : Type} [Fintype L] [Fintype Ω] [Fintype α] [DecidableEq α]
    {s : Scale} {n m l : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    (W : E.Watch R T Z) (Y : E.Watch R' T' Z')

def charged (r : ℝ) (p : Fin 2) (u : Rows l) :=
  W.reprice Y r p u ∨ 1 < Windows.lo r (number p u) - r/4

theorem charged_load (P : Y.current.Active α) (p : Fin 2)
    (h : Large s n) (hZ : Z ⊆ Z') (hz : (Z'.card : ℝ) ≤ s.p 2240000)
    {d : ℕ} {r : ℝ} {φ : P.Index → ℝ}
    (B : Bands P.layout.q φ l d r (Dyadic.unit (mesh s)))
    (hf : r ≤ s.p (-11000000)) :
    (rowLoad P.layout r p (W.charged Y r p (l:=l)) : ℝ) ≤ s.p 24277590 := by
  have he (w : Rows l) (hw : w ∈ (univ.filter (W.charged Y r p) : Finset (Rows l)))
      (ht : w ∉ (univ.filter (W.reprice Y r p) : Finset (Rows l))) :
      rowSites P.layout r p w = 0 := by
    have hf' := (mem_filter.mp hw).2.resolve_left
      (fun h => ht (mem_filter.mpr ⟨mem_univ _,h⟩))
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨i,hi,rfl⟩ := (Runs.mem_occupied P.layout.q).mp hy
    exact hf'.not_ge (((mem_block P.layout i).mp hi).1.trans (B.positions i).1.2)
  refine le_trans ?_ (W.reprice_load Y P p h hZ hz B hf)
  apply Nat.cast_le.mpr
  have hsub : (univ.filter (W.reprice Y r p) : Finset (Rows l)) ⊆
      univ.filter (W.charged Y r p) :=
    fun _ hh => mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp hh).2⟩
  exact (sum_subset hsub he).symm.le

end
end SFM.CenterUpdate.Host.Epoch.Watch
