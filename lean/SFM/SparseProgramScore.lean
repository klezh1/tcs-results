module
public import SFM.SparseProgram
public import SFM.BaseFieldFactorSize

/-!
# The measured physical score on the comparison event

The exponent cap is the same across all choices. A particular
stored shift is required to be cheap only in the analysis of
success, never when deciding which pilots to execute.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField BaseField.Slots Board Widths
open scoped Classical
noncomputable section

variable {ι Y Z V : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype Z] [Nonempty Z]
  [DecidableEq V] {K M b : ℕ} {q : ι → ℝ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {U : Finset ι} {φ : ℕ → ι → ℝ} {ζ ε : ℝ}
  (P : Plan q φ K M h R ζ U ε b) (i : Families K) (w : Rows M)
  {s : Budget.Scale} {n m N : ℕ} {D : ι → ι → ℝ} {a δ u C : ℝ}
  {y : Y → ι → ℝ} {z : Z → ι → ℝ} {A : ι → Finset V} {L : List ι}
  (B : Prepared s n m N a δ u (R i.1) C D q y z)
  (H : Reference n A q L) (k : Fin m) (x : P.Ticket i w × Fin m)

theorem positive_region {f : Finset ι → ℝ} (hp : 0 < P.survey.bill f i w) :
    Nonempty (Region (R i.1) i.2 w q) := by
  apply occupied_region (D := U)
  by_contra hn
  exact hp.ne' (P.blank f i hn)

theorem amount_le {f : Finset V → ℝ} (hf : IsSubmodular f)
    (hp : 0 < P.survey.bill (Competitor.table A f) i w) :
    (P.program i w B H x.1 x.2 k).amount f ≤
      16 * mult (Fields ι Y Z) * P.profileValue i w s y z N a δ u (Competitor.table A f)
        (greedyBase A (R i.1) i.2 w q L f) k x := by
  have hb := P.positive_region i w hp
  rw [program,dite_eq_left hb]
  exact (B.global_cost A H.disjoint i.2 w x.2 k (P.negativeMask i w x.1)
    (P.positiveMask i w x.1) (Classical.choice hb) f L).trans_le
    (P.cost i w B A H.disjoint H.all H.nodup H.sorted hf k x)

theorem score_bound {f : Finset V → ℝ} (hf : IsSubmodular f)
    (hp : 0 < P.survey.bill (Competitor.table A f) i w)
    {d : ℕ} (hd : 0 < d) (hu : u = R i.1 / d)
    {t : Instruction V ι → ℝ} (ht : (P.program i w B H x.1 x.2 k).T.good f t) :
    let J := P.program i w B H x.1 x.2 k
    J.T.M f (priorAtoms A (R i.1) i.2 w q) t + J.T.L f t / (d:ℝ)^2 ≤
      (16 * mult (Fields ι Y Z) * Scene.factor J.W (SceneScale.depth n)) *
      P.profileValue i w s y z N a δ u (Competitor.table A f)
        (greedyBase A (R i.1) i.2 w q L f) k x := by
  let J := P.program i w B H x.1 x.2 k
  exact (J.price hd hu hf ht).trans ((mul_le_mul_of_nonneg_left
    (P.amount_le i w B H k x hf hp) (Scene.factor_nn J.W _)).trans_eq (by ring))

end
end SFM.Sparse.Parity.Plan
