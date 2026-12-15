module
public import SFM.SparseCutsRow
public import SFM.BaseFieldCommon

/-!
# Exact ordinal compatibility outside the supported labels
-/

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
local notation "O" => P.ordinal i w B H x j k
local notation "l₀" => Parity.selected (R (Prod.fst i)) (Prod.snd i) w q L
local notation "u₀" => List.get (Plan.strips P i w) x

def baseRow (hr : R i.1 ≤ s.n ^ ((-1:ℝ)/3)) :=
  (O).common (B.canon_stored H.all H.nodup H.sorted H.size i.2 w j k
    (P.negativeMask i w x) (P.positiveMask i w x) hr)

variable (zero : ∀ i ∉ U, ∀ t, y t i = 0)
    {l : List (Fin (Parity.selected (R i.1) i.2 w q L).length)}
    (off : ∀ r ∈ l, r ∉ supported U (Parity.selected (R i.1) i.2 w q L))

omit [Fintype ι] [Fintype Y] [Fintype Z] [DecidableEq V] in
private theorem outside_mem (v : List ι) {r : Fin v.length} (hr : r ∉ supported U v) :
    v.get r ∉ U := fun hm => hr (mem_filter.mpr ⟨mem_univ _,hm⟩)

omit [Fintype Y] [Fintype Z] [DecidableEq V] in
include zero off in
theorem row_common (hr : R i.1 ≤ s.n ^ ((-1:ℝ)/3))
    (flat : ∀ c ∈ P.rowCuts i w B H x j k, ∀ i ∈ l, ∀ j ∈ l, c i ↔ c j) :
    (O).Common (P.baseRow i w B H x j k hr) l := by
  have st : (O).Stored := B.canon_stored H.all H.nodup H.sorted H.size i.2 w j k
    (P.negativeMask i w x) (P.positiveMask i w x) hr
  refine ⟨rfl,rfl,st.fine,(O).common_fine st,?_⟩
  refine Cuts.exterior (Y:=Y) (X:= Z ⊕ Option Y) (z := (O).main) (z':=(O).persistent)
    (l:=l) (F:=(O).F) (G:=(O).G) (F':=∅) (G':=∅) (N:=N) (q:=(O).q)
    (b:=midpoint a δ u) (u:=u) (r:=midpoint a δ u - first a δ j)
    (x:=(u₀).1 + R i.1 / 4) (y:=(u₀).2 - R i.1 / 4)
    (Cuts.flat_of flat) (fun v hv => P.left_off i w B H x j k v (off v hv))
    (fun v hv => P.right_off i w B H x j k v (off v hv))
    (fun _ _ _ _ => iff_of_false (notMem_empty _) (notMem_empty _))
    (fun _ _ _ _ => iff_of_false (notMem_empty _) (notMem_empty _))
    ?_ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  intro t r h
  have ht := zero _ (outside_mem _ (off r h)) t
  change y t ((Parity.selected (R i.1) i.2 w q L).get r) + (midpoint a δ u - first a δ j) = _
  rw [ht,zero_add]

omit [DecidableEq V] in
include zero off in
theorem row_order (hr : ¬ R i.1 ≤ s.n ^ ((-1:ℝ)/3))
    (ho : l.Pairwise fun r t => (O).q t ≤ (O).q r) :
    l.Pairwise (fun r t => (O).scene.key t ≤ (O).scene.key r) := by
  refine B.coarse_order H.all H.nodup H.sorted H.size i.2 w j k
    (P.negativeMask i w x) (P.positiveMask i w x) hr ho ?_ ?_ ?_
  · intro r h t
    exact zero _ (outside_mem _ (off r h)) t
  · intro r h a h' he hf
    exact (P.left_off i w B H x j k r (off r h)).mpr
      (lt_of_lt_of_le ((P.left_off i w B H x j k a (off a h')).mp hf) he)
  · intro r h a h' he hf
    exact (P.right_off i w B H x j k r (off r h)).mpr
      (le_trans ((P.right_off i w B H x j k a (off a h')).mp hf) he)

end
end SFM.Sparse.Parity.Plan
