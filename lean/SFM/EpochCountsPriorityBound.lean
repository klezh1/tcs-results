module

public import SFM.EpochCountsPriority
public import SFM.FrozenBankProxy
public import SFM.InternalPriceSparsePatch

/-!
# Priority measurements on the physical canonical row

The same global menu bounds its coefficients and the number of terms
of the complete local sort invoice. Both facts hold pointwise for
every ticket and every pair of phases.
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

variable (x : R.Samples P Y) (old : R.Phases)

theorem priority_bounds {G : Global n} (h : Large s n) (hm : Fintype.card V ≤ n+2)
    (hg : G.Sized) (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))
    (a z : Fin (repeats n)) :
    let K := R.rowCanon P Y S hc hs x old j i w a z
    let L := List.finRange (R.rowLabels P j i w).length
    2 * (K.scene.keys.length + K.scene.positions L * K.scene.keys.length) ≤ G.bound ∧
      ∃ d' N', Runs.Small d' N' (K.scene.Y ∘ K.scene.label) L ∧
        2^d' ≤ G.bound ∧ N' ≤ G.bound := by
  let K := R.rowCanon P Y S hc hs x old j i w a z
  have hi : Fintype.card P.Index ≤ n := by
    rw [Fintype.card_coe]
    exact card_image_le.trans (card_univ.le.trans hs)
  have hf := h.sparse_pool hm hi R.tick
  have hu : R.height j i / (R.height j i / b) ≤ s.p 65 := by
    rw [div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ (R.sparseBands P j i).positive.ne']
    exact S.upper.trans (s.mono (by decide))
  exact ⟨Scene.proxy_length h hg rfl K.segment hf hu,
    K.scene.priority_menu _ h hg S R.tick rfl (R.sparseBands P j i).period
      (R.height_bound j i) rfl hf⟩

end
end SFM.LiveProgress.Reset.Design
