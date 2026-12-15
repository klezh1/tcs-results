module

public import SFM.EpochCountsHolds
public import SFM.EpochCountsDeparture
public import SFM.EpochCountsOver

/-!
# The birth half of the controller feedback inequality

The same trajectories that pay the local bills define the births and
exits. The proof starts with local register updates and restart reasons,
then derives all stopped estimates for the corresponding ledger.
-/

@[expose] public section
namespace SFM.Prior.Control.Program
open Finset Budget Movement Resample RestrictionAudit InformationCost Information
open Ticks.History (matchingFactor)
open EpochCounts (Grid Readout Ledger)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
  {H : Ground n → Type} {s : Scale} {D : Grid s n} {ρ : Access D ι H}
  {M : Kernels.Menu (SetAt n) I J}
  {F : Program T ι B H M} {W : Task T ι H} {π : Input n ι}
  {a : Point ι (Reply I) B T} {t : ℕ} {u : Node T ι H}
  {g : Ground n} {b : ℕ} {E : Epoch g ι} {d : H g}

theorem sizes (D : Grid s n) (hn : s.n = (n:ℝ)) (hm : (matchingFactor n : ℝ)^4 ≤ s.p 1) :
    EpochCounts.Sizes s n (Index n) D.Radius := by
  exact EpochCounts.sizes hn (EpochCounts.Ground.card _) D.card
    (by rw [Scale.p,hn,Int.cast_one] at hm; exact hm)

namespace Valid
variable (v : F.Valid (W.review s π) s π)
  (c : F.Records (W.review s π) π ρ) (h : F.Restarts (W.review s π) π ρ)
include v h

theorem departed (ha : 0 < (F.paths π).μ.p a) (e f : Tag T)
    (he : (F.calendar π).begun T e a) (hf : (F.calendar π).begun T f a)
    (hlt : ((F.table π).born e).time a < ((F.table π).born f).time a) :
    F.Released π ρ a (((F.table π).born e).time a) := by
  obtain ⟨r,g,w,hs,_⟩ := v.ordered.begun e ha he
  obtain ⟨u,g',w',hs',_⟩ := v.ordered.begun f ha hf
  have hd : 0 < dimension u := by
    rw [dimension,hs']
    exact (Task.setup_stable (w'.invariant v.start.1 v.maintains) hs').1
  have hr : F.Here π a (((F.table π).born e).time a) r := ⟨w.support,w.time,w.state⟩
  have hu : F.Here π a (((F.table π).born f).time a) u := ⟨w'.support,w'.time,w'.state⟩
  rcases v.release h hr hs hu hlt hd with ⟨_,_,hw⟩|hx
  · cases hs'.symm.trans hw
  · exact hx

include c

theorem exits (hn : s.n = (n:ℝ)) (ha : 0 < (F.paths π).μ.p a) :
    (v.counts hn D).Exits (F.table π).born (F.table π).finish
      ((F.calendar π).begun T) (F.gone π) a := by
  rintro e he ⟨f,hf,hlt⟩
  have hr := v.departed h ha e f he hf hlt
  obtain ⟨_,_,_,_,htag⟩ := v.ordered.begun e ha he
  change e = tag T (((F.table π).born e).time a) at htag
  generalize hb : ((F.table π).born e).time a = j at hr htag
  obtain ⟨t,u,w,g,E,d,hs,hd,hl,hq⟩ := hr
  have hf' : ((F.table π).finish (tag T j)).time a = t := (v.ordered.work_at w hs).2.2.2.mpr hl
  subst e
  rcases hq with hq|h₁|h₂|h₃|⟨hm,h₄⟩
  · left
    rw [EpochCounts.Marks.Contraction,hb,hf']
    exact v.consumed w hs hd hq
  · exact .inr (.inl (v.aged hn c w hs hf' h₁))
  · exact .inr (.inr (.inr (.inr (v.lost w hs hf' h₂))))
  · exact .inr (.inr (.inl (v.over hn c w hs h₃)))
  · exact .inr (.inr (.inr (.inl (h₄.trans_le (v.size hn c w hs hm)))))

theorem start_cost {C : ℕ} (bounds : Bounds s (Index n) n C (horizon (Index n) T))
    (hm : (matchingFactor n : ℝ)^4 ≤ s.p 1) :
    F.epochs π ≤ s.p 1 * (s.p 32000024 + s.p 31360000 * F.omitted π) := by
  have hs := sizes D bounds.actual hm
  exact (v.counts bounds.actual D).actual_starts (F.table π).born (F.table π).finish
    ((F.calendar π).begun T) hs (EpochCounts.Marking.bands_small s hs.factor)
    (v.covered bounds.actual c) bounds (F.table π).intervals (F.gone π)
    (fun _ ha => ⟨v.distinct ha,F.growing π _,v.exits c h bounds.actual ha⟩)

end Valid
end
end SFM.Prior.Control.Program
