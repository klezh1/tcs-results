module

public import SFM.SlabLocalInitial
public import SFM.SlabLocalAccept

/-!
# Installing the measured birth data in the prior controller

A positive successful completion enters the work stage only when the
new posted charge is strictly below the cap. The first measurement is
made on the original empty set, so the plan can be launched at any
valid setup node even if no reply is stored there.
-/

@[expose] public section
namespace SFM.Prior.Control.Installation
open Finset Budget RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T t : ℕ} {Ω B : Type} [Fintype Ω] {H : Ground n → Type}
    {s : Scale} {π : Input n Ω} {u : Node T Ω H} {D : Task T Ω H}
    {g : Ground n} (J : Installation D s π t u g) (G : Grid s n) (hu : u.positive)
    (M : FiniteMenu.Global n)

abbrev Callback (B : Type) :=
  Tape M.I B → List (SetAt n) → (Ω → ℝ) → J.Data G hu → Reply M.I → H g

variable [Fintype B] (data : J.Callback G hu M B)

def next : SlabLocal.Continue n Ω (J.epoch G hu).initial.Survivor B (Board T Ω H) M :=
  fun l h w R v b =>
    {u.data with posted := posted u + fee s
                 stage := if b = true ∧ posted u + fee s < s.p 63999968
                   then .work g t (Epoch.start g Ω) (data l h w R v)
                   else .failed}

def proposal : Proposal T Ω B H M.observation :=
  let a := (J.batch G hu M).initial u.data (J.next G hu M data)
  {plan := a, alarm := fun _ l => ¬ a.passes u l}

local notation "q₀" => (J.proposal G hu M data)

theorem price : (q₀).price s u = fee s := by
  have hb : begins u := by simp [begins,J.stage]
  simp [Proposal.price,proposal,billed,Movement.flag,hb,fee]

private abbrev replyType (I : Type) [Fintype I] : Fintype (Reply I) := inferInstance

private theorem rejection_risk {I K : Type} [Fintype I]
    (m : Kernels.Menu (SetAt n) I K) (a : Batch T Ω B H m) (v : Node T Ω H)
    (h : v.positive) (x : Input n Ω)
    {F : Fintype (Reply I)}
    (hr : letI := F; RelativeGain.Guard.rejection (m.exactProblem IsSubmodular) x.sample a v h ≤
      failure n) :
    ({plan := a,alarm := fun _ l => ¬a.passes v l} : Proposal T Ω B H m).risk x v h ≤
      failure n := by
  have he : F = replyType I := Subsingleton.elim _ _
  rw [he] at hr
  exact hr

theorem admissible : Admissible (D.review s π) s π u hu q₀ := by
  refine ⟨duration J.scale (J.batch G hu M).cost,fun h => (J.active h).elim,
    fun h => (show False from h).elim,?_,?_,fun h => (lt_irrefl (0:ℝ) h).elim⟩
  · apply rejection_risk (F := inferInstance) M.observation ((J.batch G hu M).initial u.data (J.next G hu M data))
        u hu π
    exact (J.batch G hu M).initial_risk (x := π.sample) (u := u) (hu := hu) u.data (J.next G hu M data)
  · intro l _ _ _ _ h _
    exact Classical.byContradiction h

variable (l : Tape M.I B)

/-- Data common to the entire support of a completed word. -/
structure Update (v : Node T Ω H) (R : J.Data G hu) (r : Reply M.I) (b : Bool) : Prop where
  post : posted v = posted u + fee s
  cost : ((q₀).plan.calls u l : ℝ) ≤ s.p 31999682 + 1
  branch : v.data.stage = if b = true ∧ posted u + fee s < s.p 63999968
    then .work g t (Epoch.start g Ω) (data l v.paid v.weight R r) else .failed
  passed : (q₀).plan.passes u l ↔ b = true
  paid : R.Known M g.labels (J.layout G hu) v.paid
  rows : ∀ i, 0 < v.weight i →
    0 < u.weight i ∧ r = FiniteMenu.observe M.target (π.sample i).val v.paid ∧
      (b = true → R.Good g.labels (J.layout G hu) s (J.sizes G hu) (π.sample i).val)

theorem update (hs : (q₀).supports π u l) :
    ∃ R r b, J.Update G hu M data l ((q₀).finish π u l) R r b := by
  obtain ⟨R,r,b,he,hpass,hc,hknown,hrows⟩ :=
    (J.batch G hu M).initial_output (x := π.sample) (u := u) (hu := hu) u.data (J.next G hu M data) l hs.1 hs.2
  refine ⟨R,r,b,?_,?_,?_,hpass,hknown,hrows⟩
  · exact congrArg Board.posted he
  · have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
    rw [Nat.cast_add,Nat.cast_one] at hc'
    exact hc'.trans (add_le_add (J.batch G hu M).cost le_rfl)
  · exact congrArg Board.stage he

end
end SFM.Prior.Control.Installation
