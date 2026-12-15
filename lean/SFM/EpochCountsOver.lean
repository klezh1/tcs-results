module
public import SFM.EpochCountsSums

/-!
# Three public checks at the last visit

An epoch can end at a relative drift, a support overflow, or a loss
of retained mass. The observations at the closing visit, including
its newly proposed matching, are precisely the observations used to
charge these events.
-/

@[expose] public section
namespace SFM.Prior.Control.Program.Valid
open Finset Budget Movement Resample RestrictionAudit InformationCost Information
open EpochCounts (Grid Readout Ledger)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
  {H : Ground n → Type} {s : Scale} {D : Grid s n} {ρ : Access D ι H}
  {M : Kernels.Menu (SetAt n) I J}
  {F : Program T ι B H M} {W : Task T ι H} {π : Input n ι}
  {a : Point ι (Reply I) B T} {t : ℕ} {u : Node T ι H}
  {g : Ground n} {b : ℕ} {E : Epoch g ι} {d : H g}

variable (v : F.Valid (W.review s π) s π)
include v

theorem lost (w : F.Here π a t u) (he : u.data.stage = .work g b E d)
    (ht : ((F.table π).finish (tag T b)).time a = t)
    (h : ¬E.admitted (u.rows w.positive) s) :
    EpochCounts.cap s (F.table π).finish (fun e x => F.erase π e x ≠ none) (tag T b) a := by
  let y := (F.table π).finish (tag T b)
  have hw : liveAt (P M) (F.run π) π y a u :=
    ⟨w.support,ht ▸ (show t ≤ T from w.time),by rw [show y.time a = t from ht]; exact w.state⟩
  have h₀ : s.p (-31360000) ≤ prob (u.rows w.positive).p (fun i => ¬ E.keep i) := by
    rw [E.excluded]
    exact (lt_of_not_ge h).le
  have h₁ := hw.projects.probability (fun i => ¬ E.keep i)
  refine (h₀.trans_eq h₁.symm).trans (FilterEpoch.support_le (startLaw y w.support) _ _ ?_)
  intro x hx hk
  have hw' := hw.same hx
  have hh := not_not.mp (mt (v.ordered.kept hw' he x.1).mp hk)
  have hl := hw'.erasure (source T ι H) (F.stores π) (tagAt u) hh
  rw [tagAt,he] at hl
  exact hl

variable (hn : s.n = (n:ℝ)) (c : F.Records (W.review s π) π ρ)
include hn c

theorem aged (w : F.Here π a t u) (he : u.data.stage = .work g b E d)
    (ht : ((F.table π).finish (tag T b)).time a = t)
    (h : (ρ g d).aged (target π) (u.rows w.positive)) :
    Moved s (labels π) ((F.table π).born (tag T b)) ((F.table π).finish (tag T b)) a := by
  unfold Registers.aged at h
  push Not at h
  obtain ⟨i,j,hne,h⟩ := h
  let p := (g.origin i,g.origin j)
  have h₁ : prob (kernel (F.paths π).μ ((F.table π).born (tag T b)).view a)
      (fun x => labels π p.1 x ≠ labels π p.2 x) =
      distance (ρ g d).frozen.μ (target π) p.1 p.2 := by
    change prob ((F.table π).source (tag T b) a) (FilterEpoch.split (labels π) p) = _
    rw [← EpochCounts.Marking.dist,v.birth_readout c w he,distance_eq]
    rfl
  have h₂ : prob (kernel (F.paths π).μ ((F.table π).finish (tag T b)).view a)
      (fun x => labels π p.1 x ≠ labels π p.2 x) =
      distance (u.rows w.positive) (target π) p.1 p.2 := by
    rw [Stop.row,ht]
    change prob _ (FilterEpoch.split (labels π) p) = _
    rw [← EpochCounts.Marking.dist,ordinary w,distance_eq]
    rfl
  refine ⟨p.1,p.2,?_⟩
  rw [h₁,h₂]
  refine ⟨?_,h.le⟩
  rw [hn,distance_eq]
  exact (EpochCounts.Schedule.lower s hn).trans (v.open_work c w he i j hne)

theorem over (w : F.Here π a t u) (he : u.data.stage = .work g b E d)
    (h : ¬(((ρ g d).visit t (u.rows w.positive) E).stack (target π) b).Live t) :
    EpochCounts.Levels.over ((F.table π).run (labels π) D hn) a b := by
  have h' : ¬((v.rosterAt w he).stack D hn).Live t := by
    intro hl
    apply h
    intro j
    rw [v.support c w he hn j t le_rfl]
    exact hl j
  have hx := (v.rosterAt w he).over D hn h'
  rwa [(v.at_work w he).2.1] at hx

end
end SFM.Prior.Control.Program.Valid
