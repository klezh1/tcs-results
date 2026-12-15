module
public import SFM.SparseSceneEnergy
public import SFM.SparseRowMasks

/-!
# Pointwise charge of a sparse physical pilot

The comparison holds for every ticket, every phase pair and every
submodular input. It relates the pilot's own table, witness and
greedy scan to the value in the finite public trial bound.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField BaseField.Slots Board Widths
noncomputable section

variable {ι Y Z V : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype Z]
  [DecidableEq V] {K M b : ℕ} {q : ι → ℝ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {U : Finset ι} {φ : ℕ → ι → ℝ} {ζ ε : ℝ}
  (P : Plan q φ K M h R ζ U ε b) (i : Families K) (w : Rows M)
  {s : Budget.Scale} {n m N : ℕ} {D : ι → ι → ℝ} {a δ u C : ℝ}
  {y : Y → ι → ℝ} {z : Z → ι → ℝ}

def profileValue (s : Budget.Scale) (y : Y → ι → ℝ) (z : Z → ι → ℝ)
    (N : ℕ) (a δ u : ℝ) (f : Finset ι → ℝ) (g : Region (R i.1) i.2 w q → ℝ)
    (k : Fin m) :=
  P.value i w f g (storedBill s (R i.1) i.2 w q f g z N a δ u k)
    (budget (R i.1) i.2 w q f y z) (shiftBill (R i.1) i.2 w q f g y N a δ u (r := m))

theorem cost (B : Prepared s n m N a δ u (R i.1) C D q y z)
    (A : ι → Finset V) (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    {L : List ι} (h : ∀ x, x ∈ L) (hn : L.Nodup) (hs : L.Pairwise fun i j => q j ≤ q i)
    {f : Finset V → ℝ} (hf : IsSubmodular f) (k : Fin m) (x : P.Ticket i w × Fin m) :
    let F := P.negativeMask i w x.1
    let G := P.positiveMask i w x.1
    let T := B.scene A hA i.2 w x.2 k F G
    let W := B.witness A hA i.2 w x.2 k F G
    let pre := priorAtoms A (R i.1) i.2 w q
    let l := Parity.sequence (R i.1) i.2 w q L
    W.J f pre l + T.residual f pre l + T.h * Folds.gap (T.localTable f pre l) T.F T.G ≤
      16 * mult (Fields ι Y Z) * P.profileValue i w s y z N a δ u (Competitor.table A f)
        (greedyBase A (R i.1) i.2 w q L f) k x := by
  have hg := greedy_base A hA (R i.1) i.2 w q h hn hf
  have hq := greedy_optimal A (R i.1) i.2 w q h hs f
  have ht := Competitor.table_submodular A hf hA
  have hy := width_nn (R i.1) i.2 w q ht y
  have hz := width_nn (R i.1) i.2 w q ht z
  dsimp only
  rw [B.witness_cost _ _ _ _ _ _ _ _ h,B.residual _ _ _ _ _ _ _ _ h,B.table _ _ _ _ _ _ _ _ h]
  change _ + _ + R i.1 * Folds.gap _ (P.negativeMask i w x.1) (P.positiveMask i w x.1) ≤ _
  rw [P.gap_local,weighted,profileValue,value]
  exact aggregate (mult_ge _) (P.deck.bands _ i.1.isLt).positive.le (add_nonneg hy hz)
    (le_add_of_nonneg_left hy) (P.pair_le i w x.1 hg) (B.setup.contribution hg hq s ht x.2 k)
    (B.setup.stored_nn hg s k) (B.setup.fresh.shift_nn hg x.2) (P.mass_nn i w ht x.1)

end
end SFM.Sparse.Parity.Plan
