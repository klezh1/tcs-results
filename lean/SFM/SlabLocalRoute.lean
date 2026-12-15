module

public import SFM.SlabLocalDesk
public import SFM.SlabLocalCorrect
public import SFM.PriorRoute
public import SFM.RelativeGainRemembered

/-!
# Setup branch of the local policy

A successful calibration initializes the whole file at once.
The controller may impose a further invariant on this file. To prove
it one only needs the receipt of a successful, under-cap completion.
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

local notation "a₀" => (J.desk hu M B)

theorem remembered (l : Tape M.I B) (R : J.Data G hu) (r : Reply M.I)
    (h : J.Receipt G hu M (J.save hu M B) l ((a₀).finish π u l) R r) :
    Remembered ((a₀).finish π u l) := by
  have hm : Remembered u :=
    remembered_idle u (fun _ _ _ _ he => by cases J.stage.symm.trans he)
  apply hm.advance (q := a₀) (l := l) (leaving := fun _ => False)
  apply enter_work (E := Epoch.start g Ω) (d := File.start G C g (u.rows hu) R)
    J.stage (fun h => h)
  rw [J.now]
  exact h.stage

theorem route
    (handle : ∀ l R r, J.Receipt G hu M (J.save hu M B) l ((a₀).finish π u l) R r → D.record ((a₀).finish π u l)) :
    Route D π M.target u hu a₀ :=
  ⟨J.correct G hu M (J.save hu M B) handle,
    J.instructions hu M B,J.restart hu M B,J.local_filter hu M B _,
    fun h => (show False from h).elim, fun _ h => (show False from h).elim⟩

theorem hasRoute
    (handle : ∀ l R r, J.Receipt G hu M (J.save hu M B) l ((a₀).finish π u l) R r → D.record ((a₀).finish π u l)) :
    HasRoute B M.observation D π M.target u hu :=
  ⟨a₀,J.route hu M B handle⟩

end
end SFM.Prior.Control.Installation
