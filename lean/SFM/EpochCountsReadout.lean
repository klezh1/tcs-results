module
public import SFM.EpochCountsCalendar
public import SFM.EpochCountsChain
public import SFM.InformationCostVisit

/-!
# Reading the exact support and rejection test inputs

All equalities refer to the current deterministic proposal, including
zero-weight hypothetical rows. Conditional probabilities need only
agree on supported paths. The ordinary row uses every prior candidate,
while the joint probabilities also test the stored retention predicate.
-/

@[expose] public section
namespace SFM.Prior.Control.Program
open Finset Budget Movement Resample RestrictionAudit InformationCost Information
open EpochCounts (Grid Readout)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
  {H : Ground n → Type} {s : Scale} {D : Grid s n} {ρ : Access D ι H}
  {M : Kernels.Menu (SetAt n) I J}
  {F : Program T ι B H M} {A : Review T ι H} {π : Input n ι}
  {a : Point ι (Reply I) B T} {t : ℕ} {u : Node T ι H}
  {g : Ground n} {b : ℕ} {E : Epoch g ι} {d : H g}

theorem ordinary (w : F.Here π a t u) :
    Readout.raw (labels π) (kernel (F.paths π).μ ((F.paths π).info t) a) =
      Readout.raw (bits (target π)) (u.rows w.positive).p := by
  let v := instant (P M) (F.run π) π t
  have he : kernel (F.paths π).μ ((F.paths π).info t) a = (startLaw v w.support).p :=
    (v.row a).symm
  rw [he,Readout.raw,Readout.raw]
  congr 1
  · exact w.projects.means_eq _
  · exact funext fun i => funext fun j => w.projects.gap_eq (fun _ => True)
      (bits (target π) i) (bits (target π) j)

omit [Fintype I] in
theorem kept (e : Tag T) :
    EpochCounts.Marking.kept (F.erase π) e t = unremoved (F.erase π) e t := by
  funext x
  exact propext ⟨fun h j hj hh => (h j hh).not_ge hj,
    fun h j hj => lt_of_not_ge fun hm => h j hm hj⟩

theorem representatives {pin : Option Bool} {i j : Index n}
    (h : (EpochCounts.Marking.Test.missing pin).allowed (EpochCounts.Ground.active g) i j) :
    ∃ x y, x ≠ y ∧ g.origin x = i ∧ g.origin y = EpochCounts.Marking.target Sum.inl pin j := by
  obtain ⟨x,hx⟩ := (EpochCounts.Ground.active_iff g i).mp (EpochCounts.Marking.endpoints h).1
  cases pin with
  | none =>
    obtain ⟨y,hy⟩ := (EpochCounts.Ground.active_iff g j).mp h.2.1
    exact ⟨.inr x,.inr y,fun e => h.2.2 (hx.trans ((congrArg g.origin e).trans hy.symm)),hx.symm,hy.symm⟩
  | some b => exact ⟨.inr x,.inl b,by simp,hx.symm,rfl⟩

namespace Valid
variable (v : F.Valid A s π)
include v

theorem reading (w : F.Here π a t u) (he : u.data.stage = .work g b E d) :
    (F.book π).row (labels π) (tag T b) t a =
      EpochCounts.Marking.reading (bits (target π)) (u.rows w.positive).p E.keep := by
  unfold EpochCounts.Marking.Program.row EpochCounts.Marking.reading
  rw [ordinary w]
  congr 1
  funext i j
  let r := instant (P M) (F.run π) π t
  have h : kernel (F.paths π).μ ((F.paths π).info t) a = kernel (F.paths π).μ r.view a :=
    (r.row a).symm
  have ht : tagAt u = tag T b := by simp [tagAt,he]
  have hkeep : (fun i => ¬ ((source T ι H).now u).lost (tagAt u) i) = E.keep :=
    funext fun i => propext (v.ordered.kept w he i)
  have hj := w.joint (source T ι H) (F.stores π) (tagAt u) (bits (target π)) i j
  rw [hkeep] at hj
  change gap (EpochCounts.Marking.kept (F.erase π) (tag T b) t) _ _ _ = _
  rw [← ht,kept,h]
  exact hj

variable (c : F.Records A π ρ)
include c

theorem birth_readout (w : F.Here π a t u) (he : u.data.stage = .work g b E d) :
    Readout.raw (labels π) ((F.table π).source (tag T b) a) =
      Readout.raw (bits (target π)) (ρ g d).frozen.μ.p := by
  obtain ⟨r,hr,_,hμ⟩ := v.origin c w he
  rw [EpochCounts.Schedule.source,Stop.row,(v.at_work w he).2.1,hμ]
  exact ordinary hr

theorem notice (w : F.Here π a t u) (he : u.data.stage = .work g b E d) :
    (F.table π).notice (labels π) a (tag T b) =
      (EpochCounts.Ground.names g).launch b (Readout.raw (bits (target π)) (ρ g d).frozen.μ.p) := by
  obtain ⟨_,hb,ha⟩ := v.at_work w he
  rw [EpochCounts.Schedule.notice,ha,hb,v.birth_readout c w he]
  rfl

theorem good (w : F.Here π a t u) (he : u.data.stage = .work g b E d)
    (hm : (F u).marking) :
    ((ρ g d).visit t (u.rows w.positive) E).Good (target π) b := by
  have h := v.instructions w c (v.ordered.before w (by simp [enabled,he]))
  have hv := (h.at_work he hm).1
  rw [v.ordered.time w] at hv
  exact hv

theorem regular : (F.book π).Regular s (labels π) Sum.inl := by
  intro x hx e j hp pin i k hi
  obtain ⟨r,w,g',b',E',d',he,rfl,hm⟩ := v.awake hx hp
  have hh := v.good c w he hm
  rw [(v.at_work w he).2.2] at hi
  obtain ⟨p,q,hpq,hp',hq'⟩ := representatives hi
  dsimp only
  rw [v.birth_readout c w he,v.reading w he,←hp',←hq']
  refine ⟨hh.opened.separated p q hpq,?_⟩
  exact (CenterUpdate.Visit.fresh_range _ _ hh.live.fresh
    ((s.small (by decide)).trans (by norm_num)) p q).1

end Valid
end
end SFM.Prior.Control.Program
