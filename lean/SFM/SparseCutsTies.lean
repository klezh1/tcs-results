module
public import SFM.SparseCutsCover

/-! # Every unaffected position group admits the same local comparison -/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField Board Repair BaseField.Slots Folds Widths
open scoped Classical
noncomputable section

variable {ι Y Z V : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype Z]  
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


variable (zero : ∀ i ∉ U, ∀ t, y t i = 0)
include zero

omit [Fintype Y] [Fintype Z] [DecidableEq V] in
theorem clean_common (hr : R i.1 ≤ s.n ^ ((-1:ℝ)/3))
    (l : List (Fin (l₀).length)) (hL : ∃ x y, List.finRange (l₀).length = x ++ l ++ y)
    (hz : ∀ r ∈ l, r ∉ P.marked i w B H x j k) :
    (O).Common (P.baseRow i w B H x j k hr) l := by
  exact P.row_common i w B H x j k zero (fun r h e => hz r h (mem_union_left _ e)) hr
    (constant_on (O).order (P.rowCuts_mono i w B H x j k) hL
      (fun r h e => hz r h (mem_union_right _ e)))

omit [DecidableEq V] in
theorem coarse_pair (hr : ¬ R i.1 ≤ s.n ^ ((-1:ℝ)/3))
    (r t : Fin (l₀).length)
    (hr₀ : r ∉ supported U (l₀)) (ht₀ : t ∉ supported U (l₀))
    (he : (O).q r = (O).q t) : (O).scene.key r = (O).scene.key t := by
  have mono (v w' : Fin (l₀).length)
      (hv : v ∉ supported U (l₀)) (hw : w' ∉ supported U (l₀))
      (he' : (O).q v ≤ (O).q w') : (O).scene.key v ≤ (O).scene.key w' := by
    have hh := P.row_order i w B H x j k zero (l:=[w',v])
      (by simp [hv,hw]) hr (by simpa using he')
    simpa using hh
  exact le_antisymm (mono r t hr₀ ht₀ he.le) (mono t r ht₀ hr₀ he.ge)

end
end SFM.Sparse.Parity.Plan
