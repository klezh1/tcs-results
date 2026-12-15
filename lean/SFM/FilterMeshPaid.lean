module

public import SFM.FilterMeshOffer

/-!
# Reading the accepted fields on the physical support

All menu predicates use only paid information at the current site.
A window with positive charge at any retained row can therefore be
assigned one common activation. Conversely, a window without such
a row has zero charge everywhere on the retained support.
-/

@[expose] public section
namespace SFM.FilterMesh
open Finset BaseField.Windows
noncomputable section

abbrev Window (V : Type) [Fintype V] (d : ℕ) :=
  Index (Repair.Dyadic.unit d) (grids (Fintype.card V) d)

end
end SFM.FilterMesh

namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate RelativeGain BaseField BaseField.Windows
open Folds Widths FilterMesh
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
  {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : FiniteMenu.Global n} {D : Site ν f M.target l ρ P.layout}
  (U : D.Measurements r (scale P k))

def primary_paid (ρ : RestrictionAudit.Labels (Fin n) α) (l : List (Finset (Fin n))) :=
  ∀ v : Direction (Fintype.card V) d,
    Repair.primary P.layout.q (pull R.bank (plateau d) (lift P) v)
      (Masks.project ρ P.layout.A) ⊆ l.toFinset

variable (A : Frame P.layout r (scale P k) Ω)

def active_cell (w : Window V d) :=
  ∃ o ∈ A.ν.support, 0 < piece P.layout.q (FilterMesh.grids (Fintype.card V) d)
    (Sparse.oracle A o) (pull R.bank (plateau d) (lift P)) w

abbrev offerAt (w : Window V d) :=
  Offer P.layout.q (pull R.bank (plateau d) (lift P) w.1) w.1 w.2
    A.ν.support (Sparse.oracle A)

theorem inactive_cell {w : Window V d} (hw : ¬ R.active_cell P A w)
    (o : Ω) (ho : o ∈ A.ν.support) :
    piece P.layout.q (FilterMesh.grids (Fintype.card V) d)
      (Sparse.oracle A o) (pull R.bank (plateau d) (lift P)) w = 0 := by
  refine le_antisymm (le_of_not_gt fun hp => hw ⟨o,ho,hp⟩) ?_
  exact profile_nn (Sparse.oracle_submodular A o) _ _ _ _ _

variable (hM : n^2 ≤ M.bound) (paid : R.primary_paid P ρ l)

include hM paid in
theorem mesh_same {w : Window V d} (hc : Cell w.1 w.2)
    (o a : Ω) (ho : o ∈ ν.support) (ha : a ∈ ν.support) :
    Same P.layout.q (pull R.bank (plateau d) (lift P) w.1) w.1 w.2
      (Sparse.oracle U.frame o) (Sparse.oracle U.frame a) := by
  have hb := (FilterMesh.ticks_le R.size R.tick).trans hM
  have hd : d+3 ≤ M.bound :=
    (Nat.lt_two_pow_self (n := d+3)).le.trans ((FilterMesh.depth_le d).trans hb)
  rw [U.sparse_table M o ho,U.sparse_table M a ha]
  exact hc.same _ _ _ ((count_le w.1).trans hb) (M.primary le_rfl hd)
    (paid w.1) ((D.reply.same o ho).symm.trans (D.reply.same a ha)) _ _

include hM paid in
theorem mesh_offer (w : Window V d) (hw : R.active_cell P U.frame w) :
    Nonempty (R.offerAt P U.frame w) := by
  obtain ⟨o,ho,hp⟩ := hw
  obtain ⟨hl,hu⟩ := R.mesh_ends P (Sparse.oracle U.frame o) w.1 w.2 hp
  have hc : Cell w.1 w.2 := ⟨hl,hu⟩
  exact hc.offer (o₀ := o) hp (fun a ha => R.mesh_same P U hM paid (w := w) hc o a ho ha)

end
end SFM.LiveProgress.Reset.Design
