module

public import SFM.PriorSupplementSelect

/-!
# Recover the common word at an actual completion

The controller need not announce the selected word. The common reply
on the final paid list gives a common reply on the initial batch by
restriction. Every surviving input therefore identifies the same word.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}

variable {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
    {E E' : Epoch g ι} {f d : File s G ι C g} {B : Type} [Fintype B]
    {u v : Desk T G ι C} {hu : u.positive} {hn : 2 ≤ n}

variable {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}

namespace Station
variable {R : Station L M π hn t u hu b E f K}
    {A : Part T G ι C} {l : List (SetAt n)}

local notation "signal" => seen M π (l ++ u.paid)
local notation "cap₀" => (1/4) * budget π u hu b E f
local notation "law₀" => u.rows hu
local notation "alarm₀" => failure n / 2

theorem uniform_seen {L₀ : List (SetAt n)} (hl : L₀ ⊆ v.paid)
    (hs : Uniform (M.observation.exactProblem IsSubmodular) π.sample v) :
    ∃ r, ∀ i, 0 < v.weight i → seen M π L₀ i = r := by
  obtain ⟨r,hr⟩ := hs
  refine ⟨M.observation.restrictSigns L₀ r,fun i hi => ?_⟩
  have e : M.observation.restrictSigns v.paid (M.observation.signs (π.sample i).val) = r :=
    hr i hi
  rw [← e]
  change M.observation.restrictSigns L₀ (M.observation.signs (π.sample i).val) = _
  funext j
  by_cases h : (M.observation.form j).Supported L₀
  · have ht := FiniteMenu.support_mono h (fun _ hx => hl hx)
    simp only [Kernels.Menu.restrictSigns,ite_eq_left h,ite_eq_left ht]
  · simp only [Kernels.Menu.restrictSigns,ite_eq_right h]

theorem Supplement.physical (H : R.Supplement A l) :
    ∃ (more : Reply M.I → List (SetAt n)) (bad : ι → Prop),
      (∀ r, ((more r).length : ℝ) ≤ cap₀) ∧
      (∑ i, (law₀).p i * (if bad i then 1 else 0)) ≤ alarm₀ ∧
      ∀ v : Desk T G ι C, v.positive →
        Uniform (M.observation.exactProblem IsSubmodular) π.sample v →
        l ⊆ v.paid → u.paid ⊆ v.paid → (∀ i, 0 < v.weight i → 0 < u.weight i) →
        (∀ i, 0 < v.weight i → ¬ bad i ∧ more ((signal) i) ⊆ v.paid) →
        A.paid v b E R.nextFile := by
  obtain ⟨more,bad,hc,hb,hs⟩ := H.select
  refine ⟨more,bad,hc,hb,?_⟩
  intro v hv hu' hl hp hz hd
  have hsub : l ++ u.paid ⊆ v.paid := fun _ hi => (List.mem_append.mp hi).elim (@hl _) (@hp _)
  obtain ⟨r,hr⟩ := uniform_seen hsub hu'
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hv.2.ne'
  have hi' := (hv.1 i).lt_of_ne hi.symm
  obtain ⟨D,hD,hagree⟩ := hs r ⟨i,hz _ hi',hr i hi'⟩
  apply hD.2 v hv hu' hsub _ hz
  · exact fun j hj _ => ⟨hr j hj,fun e => (hd j hj).1 ((hagree j (hr j hj)).mp e)⟩
  · rw [← hr i hi']
    exact (hd i hi').2

end Station
end
end SFM.Prior.Control
