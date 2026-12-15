module

public import SFM.LiveProgressRecorded
public import SFM.RelativeGainSparseGrid

/-!
# Constructing the common exchange charge on a paid history

The decisions about the sparse strips are made from the oracle
and the support. No positive scale is needed. We then replace the
provisional exchange charge by the sum of the measured contributions.
The resulting field comparisons are on precisely the final scale.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity PressureAssembly
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (Y : R.Plans P)

theorem total_nn (A : Frame P.layout r (scale P k) Ω)
    (Q : Strips.Decisions A Y) (o : Ω) (ho : o ∈ A.ν.support) :
    0 ≤ R.total P A Y Q o := by
  refine add_nonneg (A.integral_nn (R.base P) o) (sum_nonneg fun j _ =>
    sum_nonneg fun i _ => ?_)
  rw [Frame.Windows.charge, BaseField.exposed_eq]
  exact sum_nonneg fun u _ =>
    (div_nonneg ((Y j).nonneg i u (Sparse.oracle_submodular A o)) zero_le_two).trans
      (Plan.rounding A (Q j) o ho i u).1

open MeasuredSample RelativeGain
variable {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
  {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : FiniteMenu.Global n} {D : Site ν f M.target l ρ P.layout}
  (U : D.Measurements r (scale P k))

def measure (Q : Strips.Decisions U.frame Y) : D.Measurements r (scale P k) :=
  { U with
    B := R.total P U.frame Y Q
    nonneg := R.total_nn P Y U.frame Q }

theorem measured (Q : Strips.Decisions U.frame Y)
    (o : Ω) (_ : o ∈ ν.support) :
    (R.measure P Y U Q).frame.B o = R.total P (R.measure P Y U Q).frame Y Q o := rfl

def Paid (ρ : RestrictionAudit.Labels (Fin n) α) (l : List (Finset (Fin n))) :=
  ∀ j : Entries V κ n, ∀ i : R.Groups j,
    ∀ u ∈ occupied (Sparse.activeSet (H.G.outside j.1) (lift P)) P.layout.q
      (R.height j i) (n^2) i.2,
      (Y j).addresses i u (Masks.project ρ P.layout.A) ⊆ l.toFinset

theorem decisions (hh : 2 ^ (2 * Nat.clog 2 (n^2) + 3) ≤ M.bound)
    (hp : R.Paid P Y ρ l) : Nonempty (Strips.Decisions U.frame Y) :=
  ⟨fun j => Classical.choice (U.sparse_decision M (Y j)
    (fun i => (Plan.series_limit (R.sheets.limit j.1) j.2.1 i.1).trans hh) (hp j))⟩

theorem grids (Q : Strips.Decisions U.frame Y)
    (hm : ∀ o ∈ ν.support, U.frame.B o = R.total P U.frame Y Q o)
    (hpaid : U.frame.PaidTerms M f l) (hM : 3 ≤ M.bound) (hm' : n^2+1 ≤ M.bound)
    (hh : 2 ^ (2 * Nat.clog 2 (n^2) + 3) ≤ M.bound) (hp : R.Paid P Y ρ l)
    (j : Entries V κ n) (i : R.Groups j) :
    (R.windows P U.frame Y Q j i).Grid s :=
  U.sparse_grid M (Y j) (Q j) i R.size hpaid hM hm'
    ((Plan.series_limit (R.sheets.limit j.1) j.2.1 i.1).trans hh) (hp j i)
    (fun o ho => (R.range P U.frame Y Q j i hm o ho).1)
    (fun o ho => (R.range P U.frame Y Q j i hm o ho).2)

end
end SFM.LiveProgress.Reset.Design
