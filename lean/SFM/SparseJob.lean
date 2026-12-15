module
public import SFM.SparseBlank

/-!
# Physical window jobs

Each job records its global atom list and its unmodified prefix. The
metric, the dyadic pitch, and the coefficients in all price formulas
are identical to those of its live board, even on an unused row.
-/

@[expose] public section
namespace SFM.Sparse.Board
open Finset BaseField BaseField.Slots Parity
noncomputable section

variable {α Y Z V : Type} [Fintype α] [DecidableEq α] [Fintype Y] [Fintype Z]
  [DecidableEq V] {s : Budget.Scale} {n m N M : ℕ} {D : α → α → ℝ} {q : α → ℝ}
  {y : Y → α → ℝ} {z : Z → α → ℝ} {a δ u R C : ℝ} {L : List α}

structure Job (Y Z : Type) [Fintype Y] [Fintype Z] (s : Budget.Scale) (n : ℕ)
    (R u C : ℝ) (D : α → α → ℝ) (q : α → ℝ)
    (A : α → Finset V) (pre : Finset V) (l : List α) where
  {β : Type}
  [fin : Fintype β]
  [dec : DecidableEq β]
  S : Scene V α β (Fields α Y Z)
  W : S.Witness Z
  T : S.Design l
  built : T.Built W pre
  segment : S.Segment pre l
  ordered : S.Ordered l
  atoms : S.atom = A
  center : ∀ i ∈ l, S.q (S.label i) = q i
  metric : ∀ i ∈ l, ∀ j ∈ l, S.cost i j = D i j
  height : S.h = R
  pitch : S.u = u
  size : S.n = n
  depth : S.depth = SceneScale.depth n
  floor : S.d = SceneScale.floor s
  distortion : S.C = C
  common : W.C = C

attribute [instance] Job.fin Job.dec

namespace Job
variable {A : α → Finset V} {pre : Finset V}
  (J : Job Y Z s n R u C D q A pre L)

omit [DecidableEq α] in
theorem groups {d : ℕ} (hd : 0 < d) (hu : u = R / d) :
    (J.S.keys.length:ℝ) ≤ 28 * mult (Fields α Y Z) * d :=
  group_bound hd (J.pitch.trans (hu.trans (by rw [J.height])))

def amount (f : Finset V → ℝ) :=
  J.W.J f pre L + J.S.residual f pre L +
    J.S.h * Folds.gap (J.S.localTable f pre L) J.S.F J.S.G

omit [DecidableEq α] in
theorem price [Nonempty Z] {d : ℕ} (hd : 0 < d) (hu : u = R / d)
    {f : Finset V → ℝ} (hf : IsSubmodular f) {t : Instruction V α → ℝ}
    (ht : J.T.good f t) :
    J.T.M f pre t + J.T.L f t / (d:ℝ)^2 ≤
      Scene.factor J.W (SceneScale.depth n) * J.amount f := by
  have h := pilot_bound J.built J.segment J.ordered hf ht hd
    (J.pitch.trans (hu.trans (by rw [J.height])))
  rw [J.size] at h
  exact h

end Job
end
end SFM.Sparse.Board
