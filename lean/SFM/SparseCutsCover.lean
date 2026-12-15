module
public import SFM.SparseCutsCommon
public import SFM.RelativeGainThresholds

/-! # A small patch and one common word cover the live comparison -/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField Board Repair BaseField.Slots Folds Widths
open scoped Classical
noncomputable section

variable {ι Y Z V : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype Z] [Nonempty Z] 
  [DecidableEq V] {K M b : ℕ} {q : ι → ℝ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {U : Finset ι} {φ : ℕ → ι → ℝ} {ζ ε : ℝ}
  (P : Plan q φ K M h R ζ U ε b) (i : Families K) (w : Rows M)
  {s : Budget.Scale} {n m N : ℕ} {D : ι → ι → ℝ} {a δ u C : ℝ}
  {y : Y → ι → ℝ} {z : Z → ι → ℝ} {A : ι → Finset V} {L : List ι}
  (B : Prepared s n m N a δ u (R i.1) C D q y z)
  (H : Reference n A q L) (x : P.Ticket i w) (j k : Fin m)
open RelativeGain.Trace
local notation "O" => P.ordinal i w B H x j k
local notation "l₀" => Parity.selected (R (Fin.val (Prod.fst i))) (Prod.snd i) w q L
local notation "u₀" => List.get (Plan.strips P i w) x

def marked := supported U (l₀) ∪ markers (P.rowCuts i w B H x j k)

omit [Fintype Y] [Fintype Z] [Nonempty Z] [DecidableEq V] in
theorem marked_card {t : ℕ} (ht : R i.1 = (t:ℝ)*u) :
    (P.marked i w B H x j k).card ≤
      (supported U (l₀)).card + (3*(2*t+1)+2) :=
  (card_union_le _ _).trans (Nat.add_le_add_left
    ((RelativeGain.Trace.small _).trans (P.rowCuts_card i w B H x j k ht)) _)

omit [DecidableEq V] in
theorem row_cover (zero : ∀ i ∉ U, ∀ t, y t i = 0)
    (hr : R i.1 ≤ s.n ^ ((-1:ℝ)/3)) :
    (O).design.acts ⊆ (O).patch (P.marked i w B H x j k) ++
      (P.baseRow i w B H x j k hr).design.acts :=
  (O).local_cover (supported U (l₀)) (P.rowCuts i w B H x j k) (K':=P.baseRow i w B H x j k hr)
    rfl (P.rowCuts_mono i w B H x j k) fun _ _ h f =>
      .inl (P.row_common i w B H x j k zero h hr f)

end
end SFM.Sparse.Parity.Plan
