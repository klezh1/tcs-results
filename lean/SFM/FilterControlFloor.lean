module

public import SFM.FilterControl
public import SFM.FilterBase

/-!
# All ambient labels inherit the birth separation threshold

A positive mismatch between any two original indices has the same
probability as a mismatch between two distinct surviving indices.
This also lifts the ordinary stability comparison to the whole ambient
set used by the graph sweep.
-/

@[expose] public section
namespace SFM.FilterSweep.Control
open Finset Movement Resample Budget RestrictionAudit FilterEpoch
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {g : Ground n} {s : Scale}
    {Y : ι → Finset (Fin n)} {μ ν : Law ι} {w : ι → ℝ}

theorem ordinary_eq (hv : g.Valid w Y) (hp : ∀ i, 0 < μ.p i → 0 < w i) (i j : Index n) :
    born μ (bits Y) (i,j) =
      RestrictionAudit.distance μ Y (g.leader i) (g.leader j) := by
  unfold born FilterEpoch.split RestrictionAudit.distance prob
  refine sum_congr rfl fun x _ => ?_
  rcases (μ.nonneg x).eq_or_lt with h|h
  · simp [← h]
  · simp only [flag, bits, g.bit_leader (hv x (hp x h)) i,
      g.bit_leader (hv x (hp x h)) j]
    by_cases hb : RestrictionAudit.bit (Y x) (g.leader i) = RestrictionAudit.bit (Y x) (g.leader j) <;> simp [hb]

theorem ordinary_floor (hx : s.n = (n : ℝ)) (hv : g.Valid w Y)
    (hp : ∀ i, 0 < μ.p i → 0 < w i)
    (hs : g.Separated (RestrictionAudit.distance μ Y) (s.p (-32000032)))
    (q : Index n × Index n) (hq : 0 < born μ (bits Y) q) :
    1 / (n : ℝ)^3 ≤ born μ (bits Y) q := by
  rcases q with ⟨i,j⟩
  rw [ordinary_eq hv hp] at hq ⊢
  have h : g.classify i ≠ g.classify j := by
    intro he
    rw [g.leader_eq_iff.mpr he] at hq
    simp [RestrictionAudit.distance, prob, flag] at hq
  rw [← hx]
  exact (small_radius s).trans ((s.mono (by decide : (-32000065 : ℤ) ≤ -32000032)).trans
    (hs _ _ h))

theorem ordinary_regular (s : Scale) (hv : g.Valid w Y)
    (hp : ∀ i, 0 < μ.p i → 0 < w i) (hu : ∀ i, 0 < ν.p i → 0 < w i)
    (hr : ∀ i j, i ≠ j →
      |RestrictionAudit.distance ν Y (g.origin i) (g.origin j) -
        RestrictionAudit.distance μ Y (g.origin i) (g.origin j)| ≤
          s.p (-4) * RestrictionAudit.distance μ Y (g.origin i) (g.origin j))
    (q : Index n × Index n) :
    9 / 10 * born μ (bits Y) q ≤ born ν (bits Y) q := by
  rcases q with ⟨i,j⟩
  rw [ordinary_eq hv hp, ordinary_eq hv hu]
  by_cases he : g.classify i = g.classify j
  · rw [g.leader_eq_iff.mpr he]
    simp [RestrictionAudit.distance, prob, flag]
  have hp' : 0 ≤ RestrictionAudit.distance μ Y (g.leader i) (g.leader j) :=
    prob_nonneg μ.nonneg _
  have h := (abs_le.mp (hr _ _ he)).1
  unfold Ground.leader at *
  linarith only [h, hp', mul_le_mul_of_nonneg_right
    (s.small (show (-4 : ℤ) < 0 by decide)) hp']

end
end SFM.FilterSweep.Control
