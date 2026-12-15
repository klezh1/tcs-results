module
public import SFM.FilterPrimaryPick
public import SFM.FilterPrimaryAlign
public import SFM.FiniteMenuBatch
public import SFM.RestrictionAuditPreMenu

/-!
# The common public lottery for active primary cells

The fallback offer is used only to witness nonemptiness of a region.
The selected threshold is read from the sampled word after calibration.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate RelativeGain BaseField BaseField.Windows FilterMesh FilterPilot
open Widths FiniteMenu FiniteMenu.Catalogue InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α β W : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
  {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : Global n} {D : Site ν f M.target l ρ P.layout}
  (U : D.Measurements r (scale P k)) (w : W → Window V d)

structure Pilots where
  x : ∀ a, Region (width (w a).1) (w a).2 P.layout.q
  trial : ∀ a, R.Launch P U (w a) (Parameters.repeats n) M.letters

theorem pilots (h : Large s n) (hM : M.Ready) (paid : R.primary_paid P ρ l)
    (hw : ∀ a, R.active_cell P U.frame (w a)) :
    Nonempty (R.Pilots P U w) := by
  have hn : 0 < n := by have := Sparse.SceneScale.large R.size; omega
  have size := hM.sized.finite_power (by decide : 2 ≤ 64) hn
  have rep : Parameters.repeats n ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (le_add_of_nonneg_right zero_le_one).trans (h.repetitions.trans
      ((s.mono (by decide : (1:ℤ) ≤ 32000000)).trans_eq (s.unit.trans R.size)))
  have hk := hM.primary_words hn (rep.trans (Nat.le_self_pow (by decide : 50 ≠ 0) n))
  let Z := fun a => Classical.choice (R.mesh_offer P U size paid (w a) (hw a))
  exact ⟨⟨R.seed P U.frame w Z,fun a =>
    Classical.choice (R.launch P U (w a) size paid (hw a) hk)⟩⟩

namespace Pilots
variable {R P U w} (B : R.Pilots P U w)

def batch (hA : 0 < A) : FiniteMenu.Batch n W Ω M.letters ν where
  law a := (B.trial a).draw.codes.law
  failure a := (B.trial a).failure (B.x a) A
  rate a o ho := ((B.trial a).failure_rate hA (B.x a) o ho).trans
    (Parameters.tail (by have := Sparse.SceneScale.large R.size; omega))

theorem safe {hA : 0 < A} {i : W → Fin M.letters} {o : Ω}
    (h : ¬(B.batch hA).bad i o) (a : W) :
    ¬ (B.trial a).failure (B.x a) A (i a) o :=
  (B.batch hA).safe h a

end Pilots
end
end SFM.LiveProgress.Reset.Design
