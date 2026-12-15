module
public import SFM.SparseBooking
public import SFM.SparseProgramScore

/-!
# The score of a selected trial

The measured comparison uses the activation for the chosen strip.
When all masses of a row vanish, no score is needed for the row.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField Board Slab LiveProgress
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

def score (f : Finset V → ℝ) (x : P.Ticket i w × Fin m) (k : Fin m) :=
  let J := P.program i w B H x.1 x.2 k
  J.T.M f (priorAtoms A (R i.1) i.2 w q) t + J.T.L f t / (d:ℝ)^2

def offer (f : Finset V → ℝ) (x : P.Ticket i w × Fin m) (k : Fin m) :=
  P.probability i w (Competitor.table A f) x.1 * P.score i w B H d t f x k

variable {σ β Ω : Type} [Fintype V] [Fintype σ] [LinearOrder β]
  {G : Layout V ι σ} {ord : V ↪ β} {scale : Slab.Scale ι}
  {X : Plan G.q φ K M h R ζ U ε b} (F : Frame G ord scale Ω)
  (Q : X.Decision F.ν.support (oracle F))
  (B' : Prepared s n m N a δ u (R i.1) C D G.q y z)
  (H' : Reference n G.A G.q G.order)
  (j k : Rows M → Fin m) (ht : ∀ v, (rowJob F Q i B' H' j k v).T.supports t)

theorem row_funded (o : Ω) (ho : o ∈ F.ν.support)
    {c : ℝ} (hc : 0 ≤ c)
    (hs : ¬ (∀ v ∈ F.ν.support, X.survey.bill (oracle F v) i w = 0) →
      X.offer i w B' H' d t (F.V o).f (Q.ticket i w,j w) (k w) ≤ c) :
    let S := booking F Q i B' H' j k t ht
    (windows F Q i).prob w * (S.M (F.V o).f w + S.L (F.V o).f w / (d:ℝ)^2) ≤ c := by
  change Q.prob i w * X.score i w B' H' d t (F.V o).f (Q.ticket i w,j w) (k w) ≤ c
  rw [Decision.prob]
  split
  · rw [zero_mul]
    exact hc
  · next hn =>
    rw [(Q.readings o ho i w).prob]
    exact hs hn

end
end SFM.Sparse.Parity.Plan

