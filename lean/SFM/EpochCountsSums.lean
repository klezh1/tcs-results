module

public import SFM.EpochCountsReplay
public import SFM.EpochCountsRestart

/-!
# The count data of a concrete task

The ordinary virtual check at each successful setup supplies birth
calibration on the entire positive fiber. Thus all the marker counts
can be generated before applying feedback and without any estimate
on the total amount of erased mass.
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

variable (v : F.Valid (W.review s π) s π) (hn : s.n = (n:ℝ))
include v hn

theorem calibration : (F.book π).Calibrated s (labels π) Sum.inl n := by
  intro e a ha
  by_cases h : (F.calendar π).begun T e a
  · obtain ⟨r,g,hw,hs,_⟩ := v.ordered.begun e ha h
    have ht := v.ordered.before hw (by simp [enabled,hs])
    have h₁ := (W.guarded s π hn _ ht r (hw.invariant v.start.1 v.maintains) hw.positive g hs).1
    exact Or.inr (FilterBirth.at_birth (F.paths π) (labels π) Sum.inl
      ((F.calendar π).entry T e) ha
      (hw.passed (source T ι H) (F.stores π) (bits (target π)) Sum.inl s n h₁))
  · left
    intro x hx
    by_contra he
    have hv := RelativeGain.positive_view ((F.table π).born e) hx
    have hh := (source T ι H).started (P M) (F.run π) π (blank T ι H) T enabled
      (close (fun u => (F u).leaving)) enabled_of_excluded e x he
    exact h (((F.calendar π).begun_known T e hv).mp hh)

abbrev counts (D : Grid s n) :=
  (F.book π).marks (labels π) Sum.inl D hn (v.calibration hn)

theorem covered (c : F.Records (W.review s π) π ρ) :
    (v.counts hn D).Covered :=
  (F.book π).covered _ _ D hn (v.calibration hn) W.hn (v.regular c)

omit hn in
theorem open_work (c : F.Records (W.review s π) π ρ)
    (w : F.Here π a t u) (he : u.data.stage = .work g b E d) :
    (EpochCounts.Ground.names g).separated (bits (target π)) (ρ g d).frozen.μ s := by
  obtain ⟨r,hr,hs,hμ⟩ := v.origin c w he
  rw [hμ]
  have hs' := W.separation s π _ (v.ordered.before hr (by simp [enabled,hs])) r
    (v.at_node hr) hr.positive g hs
  intro i j hij
  exact (hs' i j hij).trans_eq (distance_eq _ _ _ _)

end
end SFM.Prior.Control.Program.Valid
