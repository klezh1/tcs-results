module

public import SFM.EpochCountsScoreLine
public import SFM.InternalPriceSparseInstall
public import SFM.InternalPriceInstallPool
public import SFM.InternalPriceInvoiceCost

/-!
# The entire sparse deterministic invoice on one parity

No factor is charged for the ambient number of possible rows. The
actual list contains only the sort contributions and at most four
additional addresses per nonempty row.
-/

@[expose] public section
namespace SFM.Sparse.Parity
open Finset BaseField Board InternalPrice InformationCost Repair
open FiniteMenu FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {α ι σ Y Z : Type} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (D : Slab.Layout α ι σ) (p : Fin 2) {R : ℝ}
    [Fintype Y] [Fintype Z] {s : Budget.Scale} {n M : ℕ}
    {u C : ℝ} {q : ι → ι → ℝ}
    (J : ∀ w : Rows M, Job Y Z s n R u C q D.q D.A
      (priorAtoms D.A R p w D.q) (selected R p w D.q D.order))
    (proj : Finset α → Addr n) (G : Global n)

theorem receipts (h : Large s n) (hI : Fintype.card ι ≤ n)
    (hf : Fintype.card (Fields ι Y Z) ≤ pool n)
    (hk : ((univ.image D.q).card : ℝ) ≤ 863 * s.p 31999680) (hu : R / u ≤ s.p 65)
    {e : ℕ} (hd : Dyadic.Good s e)
    {k : ℕ} {φ : ι → ℝ} (hb : Bands D.q φ M k R (Dyadic.unit e)) (hr : R ≤ 8)
    (hG : G.Sized) (hc : Parameters.capacity n ≤ G.bound) :
    ∃ L : List (Addr n), (L.length:ℝ) ≤ s.p 31999750 ∧
      ∀ w, ∃ reads, (J w).Receipts proj G reads ∧ reads ⊆ L := by
  let F := installed D p J h hb.positive hI hf hk hu
  have hs := F.install h.reserve_price hG hc
  have hl (w : Rows M) : ∃ reads, (J w).Receipts proj G reads :=
    (J w).receipt proj G h hd hb.positions hb.period hr
      (F.invoice_bound (G:=G) h.reserve_price w)
      (hs.portion (Install.sublist (fun v => (J v).T.acts) w))
  choose l hp using hl
  refine ⟨univ.toList.flatMap l,?_,?_⟩
  · rw [List.length_flatMap,Finset.sum_map_toList]
    exact (Nat.cast_le.mpr (sum_le_sum fun w _ => (hp w).1)).trans F.invoice_total
  · intro w
    exact ⟨l w,hp w,fun _ ha => List.mem_flatMap.mpr ⟨w,mem_toList.mpr (mem_univ _),ha⟩⟩

end
end SFM.Sparse.Parity
