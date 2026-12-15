module
public import SFM.FilterPrimaryLaunch

/-!
# Public trial letters on a physical measurement site

All retained rows have the same setup, decision function and public
lottery. The pointwise quality estimate still applies to every row
separately, including when its true local width is hidden.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate RelativeGain BaseField BaseField.Windows FilterMesh FilterPilot
open Widths FiniteMenu
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A L K : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
  {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : Global n} {D : Site ν f M.target l ρ P.layout}
  (U : D.Measurements r (scale P k)) (w : Window V d)

structure Launch (L K : ℕ) where
  cell : Cell w.1 w.2
  positive : ∀ o ∈ ν.support, 0 < fee P.layout.q (pull R.bank (plateau d) (lift P) w.1)
    w.1 w.2 (Sparse.oracle U.frame o)
  same : ∀ o ∈ ν.support, ∀ u ∈ ν.support, Same P.layout.q (pull R.bank (plateau d) (lift P) w.1)
    w.1 w.2 (Sparse.oracle U.frame o) (Sparse.oracle U.frame u)
  setup : cell.Setup P.layout.q (pull R.bank (plateau d) (lift P) w.1)
    (Masks.project ρ P.layout.A) M l
  draw : PublicDraw (Fin L → ℝ × Fin (phases d)) K
  ready : ∀ o, ∀ ho : o ∈ ν.support, setup.Ready draw
    (cell.law P.layout.q (pull R.bank (plateau d) (lift P) w.1)
      (Sparse.oracle_submodular U.frame o) (positive o ho)) (f o)

theorem launch (hM : n^2 ≤ M.bound) (paid : R.primary_paid P ρ l)
    (hw : R.active_cell P U.frame w) (hk : (n^8)^L ≤ K) :
    Nonempty (R.Launch P U w L K) := by
  obtain ⟨Z⟩ := R.mesh_offer P U hM paid w hw
  have hb := (ticks_le R.size R.tick).trans hM
  have hd : d+3 ≤ M.bound :=
    (Nat.lt_two_pow_self (n := d+3)).le.trans ((FilterMesh.depth_le d).trans hb)
  obtain ⟨S,D',hg⟩ := Z.cell.controller P.layout.q (pull R.bank (plateau d) (lift P) w.1)
    (Masks.project ρ P.layout.A) ((count_le w.1).trans hb) hd (paid w.1)
    ((R.pilot_codes w.1 L).trans hk) D.reply (Sparse.oracle U.frame)
    (fun o _ => Sparse.oracle_submodular U.frame o) (fun o ho => ⟨_,U.sparse_table M o ho⟩)
  exact ⟨⟨Z.cell,Z.positive,fun o ho a ha => R.mesh_same P U hM paid (w := w) Z.cell o a ho ha,
    S,D',fun o ho => hg o ho (Z.positive o ho)⟩⟩

namespace Launch
variable {R P U w} (T : R.Launch P U w L K)

abbrev law (o : Ω) (ho : o ∈ ν.support) :=
  T.cell.law P.layout.q (pull R.bank (plateau d) (lift P) w.1)
    (Sparse.oracle_submodular U.frame o) (T.positive o ho)

def word (i : Fin K) := T.draw.codes.decode i

def accepted (i : Fin K) (a : Fin L) : Bool := (T.setup.inspect (T.word i a) D.reply.signs).1

theorem quality (hA : 0 < A) (x : Region (width w.1) w.2 P.layout.q) (o : Ω) (ho : o ∈ ν.support) :
    Trial.Quality T.draw (T.law o ho) (d+3)
      (R.primaryBill P w.1 x A (U.frame.V o).f) (4 * R.primaryBudget P w.1 w.2 (U.frame.V o).f) :=
  R.primary_quality P w.1 x hA T.cell (U.frame.V o).submodular (Cell.interval w.1 w.2)
    (T.positive o ho) T.draw (T.ready o ho).covered (T.ready o ho).law

theorem informed (i : Fin K) (a : Fin L) (o : Ω) (ho : o ∈ ν.support) :
    T.accepted i a = true ↔ (T.law o ho).accept (T.word i a) := by
  rw [accepted,D.reply.same o ho]
  exact ((T.ready o ho).informed i a).1

theorem within (i : Fin K) (a : Fin L) :
    let y := (T.word i a).1
    y ∈ points d ∧ lo (width w.1) w.2 < y ∧ y ≤ hi (width w.1) w.2 := by
  obtain ⟨o,ho⟩ := RelativeGain.Rows.nonempty ν
  have he := T.draw.codes.decode_mem i
  rw [congrArg SlabSlack.Law.support (T.ready o ho).law] at he
  exact mem_filter.mp (mem_product.mp (Fintype.mem_piFinset.mp he a)).1

end Launch
end
end SFM.LiveProgress.Reset.Design
