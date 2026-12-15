module
public import SFM.SparsePatchRow

/-! # Counting the exceptional labels of each installed trial -/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity BaseField InternalPrice
open FiniteMenu FiniteMenu.Parameters FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (Y : R.Plans P) (S : Sparse.Subdivision s b)
  (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1)
  (hs : Fintype.card α ≤ n)
  (x : R.Samples P Y) (old : R.Phases)
  (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))
  (a z : Fin (repeats n))

theorem supported_le :
    (Plan.supported (Sparse.activeSet (H.G.outside j.1) (lift P))
      (R.rowLabels P j i w)).card ≤ (R.rowSupport P j i w).card := by
  let l := R.rowLabels P j i w
  have hn : l.Nodup := P.layout.nodup.filter _
  let e : Fin l.length ↪ P.Index := ⟨l.get,List.nodup_iff_injective_get.mp hn⟩
  rw [← card_map (f:=e)]
  apply card_le_card
  intro u hu
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
  refine mem_filter.mpr ⟨(mem_filter.mp hv).2,?_⟩
  exact bounds (R:=R.height j i) (p:=i.2) (u:=w) (q:=P.layout.q)
    ⟨l.get v,Repair.Port.local_mem (R.height j i) (number i.2 w) P.layout.q P.layout.order v⟩

theorem mark_count (fresh : R.FreshRows) :
    R.MarkCount P fresh (R.rowMarks P Y S hc hs x old) b := by
  intro j i w _ a z
  have eq : R.height j i = (b:ℝ) * (R.height j i / b) :=
    (mul_div_cancel₀ _ (Nat.cast_pos.mpr S.positive).ne').symm
  exact ((Y j).marked_card i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
    (x j i w a).1 (x j i w a).2 (old j i w z) eq).trans
      (Nat.add_le_add_right (R.supported_le P j i w) _)

end
end SFM.LiveProgress.Reset.Design
