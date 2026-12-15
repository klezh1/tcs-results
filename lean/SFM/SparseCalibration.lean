module
public import SFM.SparseSelected
public import SFM.SparsePhaseSelection

/-!
# Comparing a paid trial to its deterministic energy

Every comparison uses the physical M and L of the very same pilot.
The analytic profile and the favorable stored phase enter only the
proof of the upper bound on that comparison.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField Board Widths SlabSlack
open scoped Classical
noncomputable section

variable {ι Y Z V : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype Z] [Nonempty Z]
  [DecidableEq V] {K M b : ℕ} {q : ι → ℝ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {U : Finset ι} {φ : ℕ → ι → ℝ} {ζ ε : ℝ}
  (P : Plan q φ K M h R ζ U ε b) (i : Families K) (w : Rows M)
  {s : Budget.Scale} {n m N : ℕ} {D : ι → ι → ℝ} {a δ u C : ℝ}
  {y : Y → ι → ℝ} {z : Z → ι → ℝ} {A : ι → Finset V} {L : List ι}
  (B : Prepared s n m N a δ u (R i.1) C D q y z)
  (H : Reference n A q L) (d : ℕ) (t : Instruction V ι → ℝ)
  {f : Finset V → ℝ} (k : Fin m) (x : P.Ticket i w × Fin m)

omit [Nonempty Z] in
include B H in
theorem profile_nn (hf : IsSubmodular f) :
    0 ≤ P.profileValue i w s y z N a δ u (Competitor.table A f)
      (greedyBase A (R i.1) i.2 w q L f) k x := by
  have hg := greedy_base A H.disjoint (R i.1) i.2 w q H.all H.nodup hf
  have ht := Competitor.table_submodular A hf H.disjoint
  have hr := (P.deck.bands _ i.1.isLt).positive.le
  have hmass := P.mass_nn i w ht x.1
  have hw := add_nonneg (width_nn (R i.1) i.2 w q ht y)
    (width_nn (R i.1) i.2 w q ht z)
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg hw (B.setup.stored_nn hg s k))
    (mul_nonneg hr (hmass.trans (P.mass_le_residuals i w hg x.1))))
    (B.setup.fresh.shift_nn hg x.2)) (mul_nonneg hr hmass)

theorem compare (hf : IsSubmodular f) (hp : 0 < P.survey.bill (Competitor.table A f) i w)
    (hd : 0 < d) (hu : u = R i.1 / d)
    (ht : (P.program i w B H x.1 x.2 k).T.good f t)
    {c : ℝ} (hc : 16 * Slots.mult (Fields ι Y Z) *
      Scene.factor (P.program i w B H x.1 x.2 k).W (SceneScale.depth n) ≤ c) :
    P.score i w B H d t f x k ≤ c * P.profileValue i w s y z N a δ u
      (Competitor.table A f) (greedyBase A (R i.1) i.2 w q L f) k x :=
  (P.score_bound i w B H k x hf hp hd hu ht).trans
    (mul_le_mul_of_nonneg_right hc (P.profile_nn i w B H k x hf))

end
end SFM.Sparse.Parity.Plan

