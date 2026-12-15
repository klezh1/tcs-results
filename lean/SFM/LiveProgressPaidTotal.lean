module

public import SFM.LiveProgressBillSize
public import SFM.SlabLocalPrimary
public import SFM.RelativeGainSparseGrid
public import SFM.FilterMeshIntegral

/-!
# A single paid linear form for the exchange cost

The primary profiles and the activated sparse rectangles are collected
in a disjoint sum. Both their prices and the membership decisions use
the same ordinary history. In particular the exchange cost is certified
without first assuming a paid normalization.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate InformationCost Sparse.Parity BaseField.Windows
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  (R : Design H k n d)

open MeasuredSample RelativeGain FilterMesh

variable [Fintype α] [DecidableEq α] (P : H.Active α)
    [LinearOrder β] {r : α ↪ β} (Y : R.Plans P)
    {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
    {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
    {M : FiniteMenu.Global n} {D : Site ν f M.target l ρ P.layout}
    (U : D.Measurements r (scale P k)) (Q : Strips.Decisions U.frame Y)

def valAt : R.Terms → Ω → ℝ
  | .inl v => fun o => (R.mesh_form P ρ v).eval (f o)
  | .inr ⟨j,i,w⟩ => (R.windows P U.frame Y Q j i).mass w

def mulAt : R.Terms → ℝ
  | .inl _ => step d
  | .inr ⟨j,i,w⟩ => 2 * R.height j i * (R.windows P U.frame Y Q j i).prob w

theorem valAt_paid (hM : M.Sized) (hp : R.primary_paid P ρ l) (hs : R.Paid P Y ρ l)
    (x : R.Terms) :
    Reply.Paid (ν := ν) (f := f) (l := l) M.measured (R.valAt P Y U Q x) := by
  rcases x with v|⟨j,i,w⟩
  · exact R.mesh_paid P hM hp v
  · exact U.sparse_paid M (Y j) (Q j) i w (hs j i w)

theorem mulAt_listed (hM : M.Sized) (h : Large s n) (x : R.Terms) :
    FiniteMenu.Listed M.numbers (R.mulAt P Y U Q x) := by
  rcases x with v|⟨j,i,w⟩
  · exact R.mesh_listed hM
  · exact R.coeff_listed P U.frame Y Q hM h j i w

theorem total_terms (o : Ω) (ho : o ∈ ν.support) :
    (∑ x, R.mulAt P Y U Q x * R.valAt P Y U Q x o) = R.total P U.frame Y Q o := by
  rw [Fintype.sum_sum_type,total]
  refine congrArg₂ (· + ·) (R.mesh_integral P U o ho) ?_
  rw [Fintype.sum_sigma,Strips.charge]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Frame.Windows.charge,BaseField.exposed_eq]
  rfl

theorem total_paid (hM : M.Sized) (h : Large s n)
    (he : Fintype.card (Entries V κ n) ≤ overhead n ^ 16)
    (hp : R.primary_paid P ρ l) (hs : R.Paid P Y ρ l)
    (hm : ∀ o ∈ U.frame.ν.support, U.frame.B o = R.total P U.frame Y Q o) :
    Reply.Paid (ν := ν) (f := f) (l := l) M.sums U.B :=
  (Reply.Paid.weighted (R.valAt_paid P Y U Q hM hp hs)
    (R.mulAt_listed P Y U Q hM h) M.listed_zero (R.terms_card hM h he)).congr
      (fun o ho => (R.total_terms P Y U Q o ho).trans (hm o ho).symm)

end
end SFM.LiveProgress.Reset.Design
