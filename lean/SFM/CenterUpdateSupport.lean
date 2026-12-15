module

public import SFM.CenterUpdateCross
public import SFM.LiveProgressPersistence
public import SFM.LiveProgressSame
public import SFM.EpochCountsProgress

/-!
# The chosen auxiliary support and a reusable family of coordinates

The epoch selects the first whole support above the threshold, before
any reset occurs. The active set at that radius contains at most
p(1919984) vertices. During a quiet visit the exterior is unchanged, so
the very same auxiliary coordinates still separate the contracted metric.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch
open Finset Budget EpochCounts LiveProgress LiveProgress.Reset
open scoped Classical
noncomputable section

variable {V L Ω : Type} [Fintype V] [Fintype L] [Fintype Ω] {s : Scale} {n : ℕ}
    (E : Host.Epoch s n V L Ω)

def slot : E.SlotIndex := (E.D.middle.choose,none)

theorem slot_radius (R : E.Row) :
    s.p (-960000) < R.supports.r E.slot ∧ R.supports.r E.slot ≤ 2 * s.p (-960000) :=
  E.D.middle.choose_spec

theorem slot_support (R : E.Row) :
    (R.supports.exterior E.slot)ᶜ = R.stack.support E.slot.1 R.t := by
  change ((R.stack.piece (decks E.D E.first) R.t E.slot.1 none)ᶜ)ᶜ = _
  rw [compl_compl,Stack.piece]
  exact ite_eq_left E.D.middle.choose_spec.1

theorem slot_bound (R : E.Row) :
    (((R.supports.exterior E.slot)ᶜ).card : ℝ) ≤ s.p 1919984 := by
  refine le_of_mul_le_mul_left ?_ (pow_pos (s.positive (-960000)) 2)
  conv_rhs => rw [sq,s.mul,s.mul]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (s.nn _) (E.slot_radius R).1.le 2) (Nat.cast_nonneg _)).trans (R.bound _)

namespace Watch
variable {E} {R T : E.Row} {Z : Finset V} (W : E.Watch R T Z)

theorem high_slot :
    s.p (-960000) < W.current.G.factor E.slot ∧
      W.current.G.factor E.slot ≤ 2 * s.p (-960000) :=
  E.slot_radius T

theorem full_slot : (W.current.G.outside E.slot)ᶜ = T.stack.support E.slot.1 T.t :=
  E.slot_support T

theorem slot_size : (((W.current.G.outside E.slot)ᶜ).card : ℝ) ≤ s.p 1919984 :=
  E.slot_bound T

include W in
theorem origin : E.Watch R R Z := by
  refine ⟨W.low,W.high,?_,fun _ _ => rfl,W.first,W.first,?_,?_⟩
  · intro k hk
    rw [W.same k hk]
    exact W.support _ hk
  · intro i j
    rw [sub_self,abs_zero]
    exact mul_nonneg (s.nn _) (Movement.gap_nonneg _ _ _ R.ν.nonneg)
  · intro i j o
    rw [sub_self,abs_zero]
    exact mul_nonneg (s.nn _) (Movement.gap_nonneg _ _ _ R.ν.nonneg)

theorem same_exterior : W.origin.current.G.outside E.slot = W.current.G.outside E.slot :=
  R.agrees T W.same E.slot W.high_slot.1

omit [Fintype V] in
private theorem change_set {A B : Finset V} (h : A = B)
    (hA : A.Nonempty) (hB : B.Nonempty) (d : V → V → ℝ) :
    Sparse.contract A hA d = Sparse.contract B hB d := by
  subst B
  rfl

theorem contracted :
    Boost.M W.origin.current.G E.slot = Boost.M W.current.G E.slot := by
  exact change_set W.same_exterior (W.origin.current.G.available E.slot)
    (W.current.G.available E.slot) R.visit.raw

variable [DecidableEq V]

def auxiliary :=
  (Boost.exists_net W.origin.current.G E.slot (s.p (-14912000))
    (meshSize (mesh s)) (s.nn _) (mesh_pos _)).choose

theorem auxiliary_net :
    Boost.Net W.current.G E.slot (s.p (-14912000)) (meshSize (mesh s)) W.auxiliary := by
  have h := (Boost.exists_net W.origin.current.G E.slot (s.p (-14912000))
    (meshSize (mesh s)) (s.nn _) (mesh_pos _)).choose_spec
  refine ⟨h.mesh,?_,?_,?_⟩
  · intro k i hi
    exact h.vanishes k i (W.same_exterior.symm ▸ hi)
  · intro k i j
    rw [← W.contracted]
    exact h.upper _ _ _
  · intro i j
    rw [← W.contracted]
    exact h.lower _ _

theorem same_auxiliary {T' : E.Row} {Z' : Finset V} (Y : E.Watch R T' Z') (h : Z = Z') :
    W.auxiliary = Y.auxiliary := by
  subst Z'
  rfl

end Watch
end
end SFM.CenterUpdate.Host.Epoch
