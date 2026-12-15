module

public import SFM.SlabLocalStored
public import SFM.PriorOrdinaryRank
public import SFM.CenterUpdateBoard

/-!
# The birth state of the prior controller

Ordinary separation is already checked when setup is entered. It
therefore suffices to freeze the actual launch posterior, start the
empty registers and form the birth layout on the surviving free labels.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget RestrictionAudit InformationCost
open EpochCounts (Grid)
open Ticks.History (matchingFactor)
open scoped Classical
noncomputable section

variable {n T t : ℕ} {Ω : Type} [Fintype Ω] {H : Ground n → Type}

/-- The local premises at the beginning of the setup batch. -/
structure Installation (D : Task T Ω H) (s : Scale) (π : Input n Ω)
    (t : ℕ) (u : Node T Ω H) (g : Ground n) : Prop where
  valid : (D.review s π).invariant s π t u
  stage : u.data.stage = .setup g
  scale : s.n = n
  poly : (matchingFactor n : ℝ)^4 ≤ s.p 1
  log_cap : 36 * (FilterTail.logTail s + 17) ≤ s.p 1

namespace Installation
variable {s : Scale} {π : Input n Ω} {u : Node T Ω H} {D : Task T Ω H}
    {g : Ground n}

theorem of_bounds {C N : ℕ}
    (hi : (D.review s π).invariant s π t u) (he : u.data.stage = .setup g)
    (hp : (matchingFactor n : ℝ)^4 ≤ s.p 1) (h : Bounds s (Index n) n C N) :
    Installation D s π t u g :=
  ⟨hi,he,h.actual,hp,FilterTail.log_slack h⟩

variable (J : Installation D s π t u g) (G : Grid s n) (hu : u.positive)
include J in
theorem stable : Task.stable s π u g := by
  have h := J.valid.1.2.2
  simpa only [Task.review,J.stage] using h

include J in
theorem now : u.data.past.time = t := J.valid.1.1.1

include J in
theorem active : ¬(countdown s (D.review s π).hn (D.review s π).rank).done u := by
  have htag : enabled u := by simp [enabled,J.stage]
  exact fun h => Legal.no_tag s π u J.valid.1.2.1 h htag

def frozen (g : Ground n) := Frozen.start s G g (u.rows hu)

include J in
theorem checked : (frozen G hu g).Open (target π) :=
  Frozen.checked_birth _ _ D.hn J.scale J.poly (J.stable.2.2 hu)

def epoch := (frozen G hu g).epoch (target π) t (J.checked G hu)

theorem standard : (J.epoch G hu).Standard := ⟨rfl,rfl⟩

def layout := (J.standard G hu).birth.layout

theorem sizes (z : (J.epoch G hu).initial.Survivor) :
    ((J.layout G hu).region z).card ≤ FilterTail.slabSize s := by
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [layout,CenterUpdate.Current.Active.layout_region]
  exact ((J.standard G hu).birth.region_bound z).trans (Nat.le_ceil _)

theorem limits :
    SlabLocal.Limits s n (J.epoch G hu).initial.Survivor := by
  refine ⟨J.scale,D.hn,J.log_cap,?_⟩
  let E := J.epoch G hu
  have hc : Fintype.card E.initial.Survivor ≤ Fintype.card E.SlabIndex :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  exact (Nat.cast_le.mpr hc).trans
    (SlabLocal.Birth.slab_count s E.first.p E.first.p_range)

def batch (M : FiniteMenu.Global n) :=
  SlabLocal.setup g.labels (J.layout G hu) (J.limits G hu) (J.sizes G hu) M (u.rows hu)
    (fun i => (π.sample i).val) (fun i => (π.sample i).property)

abbrev Data := SlabLocal.Stored n (J.epoch G hu).initial.Survivor

end Installation
end
end SFM.Prior.Control
