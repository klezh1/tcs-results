module

public import SFM.CenterUpdateMark
public import SFM.RestrictionAuditStable

/-!
# The ordinary layout at birth

Before any rejection there are no marks or active shortcuts. The
simultaneous update has the birth means themselves as its center, and
the real coordinates of the permanent ground form its active labels.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch
open Finset Budget EpochCounts Movement Resample
open scoped Classical
noncomputable section

variable {V L Ω : Type*} [Fintype V] [Fintype L] [Fintype Ω]
    {s : Scale} {n m : ℕ} (E : Epoch s n V L Ω)

theorem first_mass : E.first.z = 1 := by
  change prob E.μ.p (fun _ => True) = 1
  simp [prob,flag,E.μ.total]

theorem first_q (i : V) : E.first.q i = E.first.p i := by
  change ones E.first.G (E.first.X i) E.first.law.p / E.first.z = _
  rw [E.first_mass, div_one]
  change prob E.first.law.p (fun o => True ∧ E.first.X i o = true) =
    prob E.first.law.p (fun o => E.first.X i o = true)
  simp

theorem first_raw (i j : V) : E.first.raw i j = E.first.d i j := by
  rw [Visit.raw,E.first_mass,div_one]
  rfl

theorem first_fresh : E.first.Fresh E.first (s.p (-4)) := by
  intro i j
  rw [sub_self,abs_zero]
  exact mul_nonneg (s.nn _) (E.first.d_pseudo.nonneg i j)

theorem first_off : E.first.Off E.first ∅ (s.p (-960000)) := by
  constructor
  · intro i _ j _
    change E.first.d i j - E.first.d i j ≤ _
    rw [sub_self]
    exact mul_nonneg (s.nn _) (E.first.d_pseudo.nonneg i j)
  · intro i _ j _ _ _ _ _
    rw [sub_self,sub_self,sub_self,abs_zero]
    exact mul_nonneg (s.nn _) (E.first.d_pseudo.nonneg i j)

theorem first_lower : E.first.Floor s := by
  intro i j h
  rw [E.first_raw] at h ⊢
  exact (s.mono (show (-32000064 : ℤ) ≤ -32000032 by decide)).trans
    (E.separated _ _ (fun he => h (by rw [he,E.first.d_pseudo.self])))

theorem first_reject : 1 - E.first.z ≤ s.p (-31360000) := by
  rw [E.first_mass,sub_self]
  exact s.nn _

theorem first_stored : E.first.Stored E.first (s.p (-960000)) := by
  constructor
  · intro i j
    rw [sub_self,abs_zero]
    exact mul_nonneg (s.nn _) (gap_nonneg _ _ _ E.first.law.nonneg)
  · intro i j _
    rw [sub_self,abs_zero]
    exact mul_nonneg (s.nn _) (gap_nonneg _ _ _ E.first.law.nonneg)

def emptySupports (V : Type*) : Supports V Empty :=
  ⟨Empty.elim,fun i => i.elim,fun i => i.elim,Empty.elim,fun i => i.elim⟩

theorem first_correct :
    (E.first.snapshot E.first ∅ E.first_reject).Correct
      (E.coefficients.frozen E.first E.order (emptySupports V))
      (2 * (s.p (-3) / 16)) E.first.p := by
  have h₀ : 0 ≤ 2 * (s.p (-3) / 16) := by have := s.nn (-3); positivity
  refine Snapshot.correct_of_direct _ (Snapshot.initial _) ?_ ?_
  · intro i
    change |E.first.q i - E.first.p i| ≤ _
    rw [E.first_q,sub_self,abs_zero]
    exact mul_nonneg h₀ (radius_nonneg (E.first.p_range _))
  · intro i j
    change |(E.first.q i - E.first.p i) - (E.first.q j - E.first.p j)| ≤ _
    rw [E.first_q,E.first_q,sub_self,sub_self,sub_self,abs_zero]
    exact mul_nonneg h₀ (((E.coefficients.frozen E.first E.order
      (emptySupports V)).pseudo E.first.p).nonneg _ _)

def initial : Current s V Ω E.SlabIndex Empty where
  birth := E.first
  reset := E.first
  now := E.first
  lo := E.B.lo
  hi := E.B.hi
  bits₀ := E.endpoints
  bits₁ := E.endpoints
  bits := E.endpoints
  coeff := E.coefficients
  supports := emptySupports _
  priority := E.order
  marks := ∅
  free₀ := notMem_empty _
  free₁ := notMem_empty _
  high t := t.elim
  base_fresh := E.first_fresh
  base_mass := E.first_reject
  base_off := E.first_off
  base_lower := E.first_lower
  mass := E.first_reject
  fresh := E.first_fresh
  off := E.first_off
  lower := E.first_lower
  stored := E.first_stored
  intervals := E.line.intervals
  small := E.labels
  rounding := round s
  c := E.first.p
  correct := E.first_correct

theorem all_safe (z : E.SlabIndex) : E.initial.safe z := by
  intro i hi
  exact (notMem_empty i hi).elim

variable {E}
open RestrictionAudit

/-- The names of the two constants in the standard augmented label set. -/
structure Standard (E : Host.Epoch s n (Index m) L Ω) : Prop where
  low : E.B.lo = .inl false
  high : E.B.hi = .inl true

namespace Standard
variable {E : Host.Epoch s n (Index m) L Ω} (U : E.Standard)
include U

theorem live (x : Fin m) : E.initial.live (.inr x) := by
  have hl := E.separated (.inr x) E.B.lo (by rw [U.low]; simp)
  have hu := E.separated (.inr x) E.B.hi (by rw [U.high]; simp)
  change s.p (-32000032) ≤ E.first.d (.inr x) E.B.lo at hl
  change s.p (-32000032) ≤ E.first.d (.inr x) E.B.hi at hu
  rw [(E.endpoints.ordinary_edges _).1] at hl
  rw [(E.endpoints.ordinary_edges _).2] at hu
  change 0 < E.first.q (.inr x) ∧ E.first.q (.inr x) < 1
  rw [E.first_q]
  constructor <;> linarith only [hl,hu,s.positive (-32000032)]

def birth : E.initial.Active (Fin m) where
  vertex := Sum.inr
  live := U.live
  apart x y h := by
    change E.first.raw (.inr x) (.inr y) ≠ 0
    rw [E.first_raw]
    exact ((s.positive _).trans_le (E.separated _ _ (mt Sum.inr.inj h))).ne'

end Standard
end
end SFM.CenterUpdate.Host.Epoch

