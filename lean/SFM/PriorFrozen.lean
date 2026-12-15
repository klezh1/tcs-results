module

public import SFM.FiniteMenuPilotWord

/-!
# Reusing successful shifts in a fresh comparison experiment

For any coordinates with a previously successful choice, replace their
probability laws by point masses. The alarm predicates are identical.
The next experiment still uses the correct conditional law, including
when only some of the old coordinates were kept.
-/

@[expose] public section
namespace SFM.FiniteMenu.Batch
open Finset SlabSlack Parameters
open scoped Classical
noncomputable section

variable {n K : ℕ} {I J L Ω : Type} {ν : SlabSlack.Law Ω}
    (P : Batch n I Ω K ν)

def point (j : Fin K) : Resample.Law (Fin K) where
  p i := if i = j then 1 else 0
  nonneg _ := by split <;> norm_num
  total := by simp

def Certified (w : I → Option (Fin K)) :=
  ∀ i j, w i = some j → ∀ o ∈ ν.support, ¬ P.failure i j o

def force (w : I → Option (Fin K)) (h : P.Certified w) : Batch n I Ω K ν where
  law i := (w i).elim (P.law i) point
  failure := P.failure
  rate i o ho := by
    cases hw : w i with
    | none => exact P.rate i o ho
    | some j =>
      have hz := h i j hw o ho
      rw [sum_eq_single j]
      · rw [ite_eq_right hz,mul_zero]; exact error_nn _
      · intro i' _ hi'
        simp [point,hi']
      · intro hn
        exact (hn (mem_univ _)).elim

def fixed (w : I → Option (Fin K)) (u : I → Fin K) : Prop :=
  ∀ i j, w i = some j → u i = j

variable [Fintype I]

theorem agrees {w : I → Option (Fin K)} (h : P.Certified w)
    {u : I → Fin K} (hu : u ∈ (P.force w h).joint.support) : fixed w u := by
  intro i j he
  have hi := (mem_filter.mp (Joint.supported _ hu i)).2
  change 0 < ((w i).elim (P.law i) point).p (u i) at hi
  by_contra hn
  simp [he,point,hn] at hi

variable {M : Global n} [Fintype J] [Fintype L]
    (A : Batch n I Ω M.letters ν) (B : Batch n J Ω M.letters ν)
    (C : (J → Fin M.letters) → Batch n L Ω M.letters ν)
    {w : J → Option (Fin M.letters)} (hw : B.Certified w)

theorem fixed_on_pilots {u : Word M I J L}
    (hu : u ∈ (A.pilots (B.force w hw) C).law.support) :
    fixed w u.2.1 := by
  exact B.agrees hw (mem_sigma.mp (mem_sigma.mp hu).2).1

theorem same_bad :
    (A.pilots (B.force w hw) C).bad = (A.pilots B C).bad := rfl

end
end SFM.FiniteMenu.Batch
