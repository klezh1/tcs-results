module

public import SFM.PriorSupplement
public import SFM.FiniteMenuPilotWord

/-!
# Retained rows with a given first reply

The trial laws are common to the whole cell. The weights of the example
law on its support do not enter the alarm estimate, which is pointwise.
After the deterministic purchase only the surviving subset matters.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u v : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)

structure FrontLaw (R : Station L M π hn t u hu b E f K) (l : List (SetAt n)) (r : Reply M.I) where
  ν : SlabSlack.Law ι
  member : ∀ i, i ∈ ν.support ↔ 0 < u.weight i ∧ E.keep i ∧ seen M π (l ++ u.paid) i = r

variable {R} {l : List (SetAt n)} {r : Reply M.I}

namespace FrontLaw

theorem exists_of (h : ∃ i, 0 < u.weight i ∧ E.keep i ∧ seen M π (l ++ u.paid) i = r) :
    Nonempty (R.FrontLaw l r) := by
  let S := univ.filter fun i => 0 < u.weight i ∧ E.keep i ∧ seen M π (l ++ u.paid) i = r
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  refine ⟨⟨⟨S,fun _ => (S.card:ℝ)⁻¹,fun _ _ => by positivity,?_⟩,?_⟩⟩
  · rw [sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne')
  · simp [S]

variable (D : R.FrontLaw l r)

def read : LiveProgress.Reply D.ν (fun i => (π.sample i).val) M.target (l ++ u.paid) :=
  ⟨r,fun i hi => ((D.member i).mp hi).2.2.symm⟩

theorem sub : D.ν.support ⊆ R.center.law.support :=
  fun i hi => (R.center.kept i).mpr ⟨((D.member i).mp hi).2.1,((D.member i).mp hi).1⟩

end FrontLaw

def ReadyWord (A : Part T G ι C) (D : R.FrontLaw l r) :=
  ∃ (X : Type) (law : SlabSlack.Law X) (bad : X → ι → Prop) (asks : X → List (SetAt n)),
    (∀ i ∈ D.ν.support, law.mean (fun w => if bad w i then 1 else 0) ≤ failure n / 2) ∧
    (∀ w ∈ law.support, (asks w).length ≤ ((1/4:ℝ) * budget π u hu b E f) ∧
      ∀ v : Desk T G ι C, v.positive →
        Uniform (M.observation.exactProblem IsSubmodular) π.sample v →
        l ++ u.paid ⊆ v.paid → asks w ⊆ v.paid →
        (∀ i, 0 < v.weight i → E.keep i → i ∈ D.ν.support ∧ ¬ bad w i) →
        A.paid v b E R.nextFile)

theorem supplement_of_ready (R : Station L M π hn t u hu b E f K) (A : Part T G ι C)
    (l : List (SetAt n))
    (vacant : ∀ v : Desk T G ι C, (∀ i, 0 < v.weight i → ¬ E.keep i) →
      A.paid v b E R.nextFile)
    (hw : ∀ r, ∀ D : R.FrontLaw l r, ReadyWord A D) :
    R.Supplement A l := by
  intro r _
  by_cases hp : ∃ i, 0 < u.weight i ∧ E.keep i ∧ seen M π (l ++ u.paid) i = r
  · obtain ⟨D⟩ := FrontLaw.exists_of (R := R) hp
    obtain ⟨X,law,bad,asks,hb,ha⟩ := hw r D
    refine ⟨X,law,bad,asks,fun i hi hi' eq => hb i ((D.member i).mpr ⟨hi,hi',eq⟩),?_⟩
    intro w h
    refine ⟨(ha w h).1,fun v hv hv' hl ha' hprev hs =>
      (ha w h).2 v hv hv' hl ha' (fun i hi hk => ?_)⟩
    exact ⟨(D.member i).mpr ⟨hprev i hi,hk,(hs i hi hk).1⟩,(hs i hi hk).2⟩
  · let law : SlabSlack.Law Unit := ⟨univ,fun _ => 1,by simp,by simp⟩
    refine ⟨Unit,law,fun _ _ => False,fun _ => [],fun i hi hk hs =>
      False.elim (hp ⟨i,hi,hk,hs⟩),fun _ _ => ⟨?_,?_⟩⟩
    · simp only [List.length_nil,Nat.cast_zero]
      exact mul_nonneg (by norm_num) (budget_nonneg _ _ _ _ _ _)
    · exact fun v _ _ _ _ hprev hs => vacant v fun i hi hk =>
        hp ⟨i,hprev i hi,hk,(hs i hi hk).1⟩

end
end SFM.Prior.Control.Station
