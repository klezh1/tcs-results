module

public import SFM.FilterSliceTrace

/-!
# Recovering the source of a first deletion

A rejection can first appear only at a work boundary. The preceding
plan either performed the initial quiet decision, or the preceding
single step charged a merger or a graph overflow. Later rejections of
the same row require no further cause.
-/

@[expose] public section
namespace SFM.Prior.Control.Program
open Finset Budget RestrictionAudit InformationCost Information Movement Resample
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}
    {I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J}
    (F : Program T ι B H M) (π : Input n ι) (forecast : Node T ι H → ι → Prop) (e : Tag T)

abbrev initialLoss := (source T ι H).initial_loss (P M) (F.run π) π (blank T ι H) T enabled
  (fun u => (F u).first) forecast e

variable {F π forecast e} {s : Scale} {A : Review T ι H} {D : FilterAccess ι H}
    {x : World ι I B T} {t : ℕ} {r : Node T ι H}

theorem rejected (hx : 0 < (F.paths π).μ.p x) (h : (F.log π).hit e x t) :
    ∃ r, F.At π x t r ∧ tagAt r = e ∧
      ∃ g b E d, r.data.stage = .work g b E d ∧ ¬E.keep x.1 := by
  obtain ⟨ht,he,hx'⟩ := h
  change (source T ι H).tag (F.atTime π t x) = e at he
  change (source T ι H).marked (F.atTime π t x) x.1 at hx'
  rcases read_cases (P M) (F.run π) π t x with ⟨r,hr⟩ | ⟨p,hp⟩
  · change F.atTime π t x = Macro.start r at hr
    rw [hr] at he hx'
    refine ⟨r,⟨hx,ht,hr⟩,he,?_⟩
    change excluded r x.1 at hx'
    rw [excluded] at hx'
    cases hs : r.data.stage with
    | work g b E d =>
      rw [hs] at hx'
      exact ⟨g,b,E,d,rfl,hx'⟩
    | _ => simp [hs] at hx'
  · change (F.atTime π t x).data = .busy p at hp
    simp [Source.marked,hp] at hx'

namespace Slice
variable (S : F.Slice π e) (V : F.Valid A s π) (C : F.Filtered A s π D forecast)

theorem initial_kept (x : World ι I B T) : S.timeline.keep 0 x := by
  intro j hj hh
  obtain rfl := Nat.eq_zero_of_le_zero hj
  have hr := (((F.log π).first _ _ _).mp hh).1.2.2
  change excluded (State.initial π (blank T ι H)) x.1 at hr
  exact hr.elim

theorem first_hit (hk : S.timeline.keep t x) (hn : ¬S.timeline.keep (t+1) x) :
    (F.log π).hit e x (t+1) := by
  have hx : (F.log π).erase e x = some (t+1) := by
    by_contra h
    apply hn
    intro j hj
    rcases hj.eq_or_lt with he | he
    · exact he.symm ▸ h
    · exact hk j (Nat.le_of_lt_succ he)
  exact (((F.log π).first _ _ _).mp hx).1

include V C in
theorem loss (ht : t < T) (hx : 0 < S.law.p x)
    (hk : S.timeline.keep t x) (hn : ¬S.timeline.keep (t+1) x) :
    F.initialLoss π forecast e x ∨
    (∃ q, F.issued π e t x = some q ∧
      FilterEpoch.split (RelativeGain.bits Prod.fst (bits (target π))) q x) ∨
    S.timeline.awake t x ∧ ¬FilterSweep.within (RelativeGain.bits Prod.fst (bits (target π)))
      s (S.timeline.frame (t+1) x) x := by
  obtain ⟨r,v,hr,g,b,E,d,hs,hd⟩ := rejected (S.positive hx) (S.first_hit hk hn)
  obtain ⟨i,u,h⟩ := V.previous_visit v (Nat.succ_pos _)
  have hi : i ≤ t := Nat.le_of_lt_succ h.later
  have hiT := hi.trans_lt ht
  have hw := h.after V C
  rcases h.source V hs with ⟨h₁,h₂,h₃⟩ | ⟨hb,E',d',hu⟩
  · have hs' : r.data.stage = .work g u.data.past.time E d := by rwa [h₂,h₁]
    exact (hd ((hw.enter _ _ _ h₃ hs').2.2 _)).elim
  have htag : tagAt u = e := by rw [tagAt,hu]; rw [tagAt,hs] at hr; exact hr
  have hpre : E'.keep x.1 :=
    (S.kept V h.first htag hu).mp (fun j hj => hk j (hj.trans hi))
  rcases hw.remove _ _ _ _ _ _ hu hs x.1 hpre hd with ⟨hf,hpred⟩ | ⟨hlen,hcause⟩
  · have hfirst := (V.filter_at C h.first hiT).launch.first _ _ _ _ hu hf
    have hno := (S.scan V C hx h.first htag hu).pending hfirst
    have hc : F.checks π e i x := (checks_at h.first).mpr
      ⟨hiT,by simp [enabled,hu],htag,hf⟩
    apply Or.inl
    apply (source T ι H).initial_loss_at (P M) (F.run π) π (blank T ι H)
      T enabled (fun a => (F a).first) forecast e hc hno
    rw [read_at (t := i) _ _ h.first.state]
    exact hpred
  · have htime := h.time
    rw [hlen] at htime
    have hti : t = i := Nat.succ.inj htime
    subst i
    rcases hcause with ⟨q,hq,hm⟩ | ⟨hsw,hbill⟩
    · exact .inr (.inl ⟨q,by rw [issued_at h.first,ite_eq_left htag,hq],hm⟩)
    · have htime' : S.time ≤ t := ((S.same_work V hx v hr hs).1.symm.le.trans hb.le)
      rw [(S.scan V C hx v hr hs).store] at hbill
      exact .inr (.inr ⟨(S.awake h.first).mpr ⟨htime',htag,hsw⟩,hbill⟩)

end Slice
end
end SFM.Prior.Control.Program
