module

public import SFM.EpochCountsInvoice
public import SFM.EpochCountsRowLoad
public import SFM.SparseRowPool

/-!
# Repricing a subset of the sparse pilot rows

The mask is fixed before any trial. The full trial schedule bounds all
individual instructions. Only the row positions in the mask enter the
invoice for the current station.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity BaseField InformationCost InternalPrice
open FiniteMenu FiniteMenu.Parameters FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (Y : R.Plans P) (S : Sparse.Subdivision s b)
  (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1)
  (hs : Fintype.card α ≤ n)

variable (x : R.Samples P Y) (old : R.Phases) (proj : Finset α → Addr n) (G : Global n)

abbrev FreshRows := ∀ j : Entries V κ n, R.Groups j → Rows (n^2) → Prop

variable (fresh : R.FreshRows) (C : ℝ)

def Loads := ∀ j i, (rowLoad P.layout (R.height j i) i.2 (fresh j i) : ℝ) ≤ C

def maskPool :=
  Install.pool fun c : R.Ballot =>
    (univ.filter (fresh c.1 c.2.1)).toList.flatMap (R.actions P Y S hc hs x old c)

theorem mask_sub : R.maskPool P Y S hc hs x old fresh ⊆ R.trialPool P Y S hc hs x old := by
  intro I hI
  obtain ⟨c,ht⟩ := (Install.member I).mp hI
  obtain ⟨w,_,hw⟩ := List.mem_flatMap.mp ht
  exact (Install.member I).mpr ⟨c,(Install.member I).mpr ⟨w,hw⟩⟩

theorem mask_row (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2)) (hf : fresh j i w) :
    R.rowPool P Y S hc hs x old j i w ⊆ R.maskPool P Y S hc hs x old fresh := by
  intro I hI
  obtain ⟨⟨a,z⟩,ht⟩ := (Install.member I).mp hI
  exact (Install.member I).mpr ⟨⟨j,i,a,z⟩,
    List.mem_flatMap.mpr ⟨w,mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,hf⟩),ht⟩⟩

structure MaskedInvoice where
  fixed : List (Addr n)
  fits : Schedule.Fits (R.maskPool P Y S hc hs x old fresh) G
  steps : ((R.maskPool P Y S hc hs x old fresh).length:ℝ) ≤ s.p 31999825
  cost : (Schedule.cost (R.maskPool P Y S hc hs x old fresh) n:ℝ) ≤ s.p 31999840
  bound : (fixed.length:ℝ) ≤ s.p 31999758
  price : (fixed.length:ℝ) + (Schedule.cost (R.maskPool P Y S hc hs x old fresh) n:ℝ) ≤
      (overhead n : ℝ)^3200 * C
  receipts : ∀ j i w, fresh j i w → ∀ a z,
    ∃ reads, (R.trialJob P Y S hc hs x old j i w a z).Receipts proj G reads ∧ reads ⊆ fixed

theorem all_loads (hk : ((univ.image H.q).card : ℝ) ≤ 863*s.p 31999680) :
    R.Loads P fresh (863*s.p 31999680) :=
  fun j i => (Nat.cast_le.mpr (rowLoad_total P.layout i.2
    (R.sparseBands P j i).positive _)).trans (P.profile_count hk)

end
end SFM.LiveProgress.Reset.Design
