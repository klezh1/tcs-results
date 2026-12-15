module

public import SFM.SlabLocalProposal
public import SFM.PriorFile
public import SFM.EpochCountsRestart

/-!
# Birth-time controller instructions

All positive completions either fail or initialize a work file with
the actual posterior, saved width forms, an empty graph store and no
cache. The corresponding register and filter checks are independent
of the application-specific work invariant.
-/

@[expose] public section
namespace SFM.Prior.Control.Installation
open Finset Budget RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T t : ℕ} {Ω : Type} [Fintype Ω]
    {s : Scale} {π : Input n Ω} {G : Grid s n} {C : Ground n → Type}
    {u : Desk T G Ω C} {D : Task T Ω (File s G Ω C)}
    {g : Ground n} (J : Installation D s π t u g)
    (hu : u.positive) (M : FiniteMenu.Global n) (B : Type) [Fintype B]

omit [Fintype B] in
def save : J.Callback G hu M B :=
  fun _ _ _ R _ => File.start G C g (u.rows hu) R

abbrev desk := J.proposal G hu M (J.save hu M B)

local notation "a₀" => (J.desk hu M B)

theorem result (l : Tape M.I B) (hs : (a₀).supports π u l) :
    ((a₀).finish π u l).data.stage = .failed ∨ ∃ R : J.Data G hu,
      ((a₀).finish π u l).data.stage = .work g u.data.past.time (Epoch.start g Ω)
        (File.start G C g (u.rows hu) R) := by
  obtain ⟨R,r,b,w⟩ := J.update G hu M (J.save hu M B) l hs
  by_cases ok : b = true ∧ posted u + fee s < s.p 63999968
  · right
    refine ⟨R,?_⟩
    rw [J.now]
    exact w.branch.trans (ite_eq_left ok)
  · exact .inl (w.branch.trans (ite_eq_right ok))

theorem instructions : Instructions (File.records G Ω C) π u hu a₀ := by
  refine ⟨fun _ => ⟨le_rfl,le_rfl⟩,fun h => (show False from h).elim,?_,?_⟩
  · intro g' hg l hl E d hd
    cases J.stage.symm.trans hg
    rcases J.result hu M B l hl with hn|⟨R,h⟩
    · cases hn.symm.trans hd
    · cases h.symm.trans hd
      rfl
  · intro _ _ _ _ h
    cases J.stage.symm.trans h

theorem restart : Restart (File.records G Ω C) π u hu a₀ := by
  apply Restart.stays
  intro l hl
  rcases J.result hu M B l hl with hf|⟨R,h⟩
  · right
    simp only [stopped,hf]
  · left
    simp only [check,h]

theorem local_filter (forecast : Desk T G Ω C → Ω → Prop) :
    (File.view G Ω C).Local s π forecast u hu a₀ := by
  refine FilterAccess.enter ⟨fun h => h,rfl,fun h => h⟩ J.stage ?_
  intro l hl
  rcases J.result hu M B l hl with hf|⟨R,h⟩
  · left
    intro _ _ _ _ h
    cases hf.symm.trans h
  · exact .inr ⟨_,_,h,rfl,rfl,fun _ => trivial⟩

end
end SFM.Prior.Control.Installation
