module

public import SFM.FilterSliceTrace

/-!
# Physical identification events and their conditional prices

A proposed identification is public. Its disallowed rows are removed
at the immediately following work state. While another identification
may intervene, the mandatory administrative steps cannot end without
a subsequent sweep.
-/

@[expose] public section
namespace SFM.Prior.Control.Program.Slice
open Finset Budget RestrictionAudit InformationCost Information Movement Resample
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}
    {I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J}
    {F : Program T ι B H M} {π : Input n ι} {e : Tag T}
    {s : Scale} {A : Review T ι H} {D : FilterAccess ι H}
    {forecast : Node T ι H → ι → Prop}
    {x : World ι I B T} {t : ℕ} {q : Index n × Index n}
    (S : F.Slice π e) (V : F.Valid A s π) (C : F.Filtered A s π D forecast)

structure Issued (S : F.Slice π e) (D : FilterAccess ι H)
    (x : World ι I B T) (t : ℕ) (q : Index n × Index n) where
  r : Node T ι H
  v : F.At π x t r
  E : Epoch S.ground ι
  d : H S.ground
  stage : r.data.stage = .work S.ground S.time E d
  chosen : (F r).merging = some q
  u : Node T ι H
  w : F.At π x (t+1) u
  E' : Epoch S.ground ι
  d' : H S.ground
  next : u.data.stage = .work S.ground S.time E' d'
  due : D.due d'
  agrees : ∀ i, E'.keep i → bits (target π) q.1 i = bits (target π) q.2 i
  emits : S.ground.emits E.live E'.live (some q)

include V C in
theorem issue (hx : 0 < S.law.p x) (ht : t < T) (h : F.issued π e t x = some q) :
    Nonempty (S.Issued D x t q) := by
  obtain ⟨r,v,hr,hq⟩ := issue_ready (S.positive hx) ht h
  obtain ⟨g,b,E,d,hs⟩ := (V.filter_at C v ht).launch.work (.inr (.inl
    (by rw [hq]; simp)))
  obtain ⟨hb,hg⟩ := S.same_work V hx v hr hs
  subst b g
  obtain ⟨j,u,hj⟩ := V.next_visit v ht
  have hp := hj.after V C
  obtain ⟨hl,E',d',hu,hd,ha⟩ := hp.move _ _ _ _ hs q hq
  have hm := (hp.stay _ _ _ _ _ _ hs hu).2.2.1
  rw [hq] at hm
  have hj' := hj.time
  rw [hl] at hj'
  subst j
  exact ⟨⟨r,v,E,d,hs,hq,u,hj.last,E',d',hu,hd,ha,hm⟩⟩

include V C in
theorem next_sweep (hx : 0 < S.law.p x) (ht : t < T) (h : F.issued π e t x = some q) :
    ∃ u, t < u ∧ u < T ∧ S.timeline.awake u x := by
  generalize hcost : T - t = m
  induction m using Nat.strong_induction_on generalizing t q with
  | ind m ih =>
    obtain ⟨z⟩ := S.issue V C hx ht h
    have hu : t+1 < T := V.ordered.before z.w (by simp [enabled,z.next])
    have he : tagAt z.u = e := by rw [tagAt,z.next]; exact S.tag V
    have hf := (V.filter_at C z.w hu).launch.required _ _ _ _ z.next z.due
    rcases hf with hw | hm
    · have hb : S.time < t+1 := (V.ordered.path z.w z.next).1
      exact ⟨t+1, Nat.lt_succ_self _, hu,(S.awake z.w).mpr ⟨hb.le,he,hw⟩⟩
    · obtain ⟨q',hq⟩ := Option.ne_none_iff_exists'.mp hm
      have hh : F.issued π e (t+1) x = some q' := by rw [issued_at z.w, ite_eq_left he,hq]
      obtain ⟨u,h₁,h₂⟩ := ih _ (by omega : T-(t+1)<m) hu hh rfl
      exact ⟨u,by omega,h₂⟩

include V C in
theorem price (hx : 0 < S.law.p x) (ht : t < T) (h : F.issued π e t x = some q) :
    let p := kernel S.law ((F.paths π).info t) x
    let z := prob p (S.timeline.keep t)
    let X := RelativeGain.bits Prod.fst (bits (target π))
    0 < z ∧ gap (S.timeline.keep t) (X q.1) (X q.2) p / z ≤ s.p (-32000064) := by
  obtain ⟨z⟩ := S.issue V C hx ht h
  have hb : S.time < t := (V.ordered.path z.v z.stage).1
  have he : tagAt z.r = e := by rw [tagAt,z.stage]; exact S.tag V
  have hp := (V.filter_at C z.v ht).launch.cheap _ _ _ _ z.stage q z.chosen
  let U := instant (P M) (F.run π) π t
  have hrow : kernel S.law ((F.paths π).info t) x = kernel (F.paths π).μ U.view x :=
    (branch_kernel _ S.ready.support hx hb.le).trans (U.row x).symm
  have hk : prob (kernel (F.paths π).μ U.view x) (S.timeline.keep t) =
      prob (z.r.rows z.v.positive).p z.E.keep :=
    z.v.event _ _ fun _ hw => S.kept V (z.v.same hw) he z.stage
  have hgap := z.v.joint (source T ι H) V.ordered.stores e (bits (target π)) q.1 q.2
  have hg : (fun i => ¬((source T ι H).now z.r).lost e i) = z.E.keep := by
    have hkept := V.ordered.kept z.v z.stage
    rw [he] at hkept
    exact funext fun i => propext (hkept i)
  rw [hg] at hgap
  dsimp only
  rw [hrow,hk]
  exact ⟨z.E.retained_pos _ s hp.1, (congrArg (fun y => y / _) hgap).trans_le hp.2⟩

end
end SFM.Prior.Control.Program.Slice
