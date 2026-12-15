module

public import SFM.InformationCostChronology
public import SFM.InformationCostRetention

/-!
# Correspondence between the public work state and the rejection log

The equivalence is simultaneous for all prior rows. A row which was
removed stays removed during the epoch, and no earlier epoch can share
the setup's tag. At setup the retained event is still the full space.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset RestrictionAudit InformationCost Movement Information
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}
    {Ω Code A R Y B τ : Type} {S : List (SetAt n) → Type}
    [Fintype ι] [Fintype B]
    {P : Kernels.Problem Ω Code (SetAt n) A R Y S}
    {M : Macro ι (SetAt n) R Y B (Board T ι H) τ S}
    {π : Kernels.Law Ω ι} {I : ℕ → Node T ι H → Prop}
    {leaving : Node T ι H → Prop}

variable [Fintype R] {u : Stop (histories P M π)} {a : Point ι R B T}
    {r : Node T ι H} {g : Ground n} {b t : ℕ} {E : Epoch g ι} {d : H g}

namespace Ordered
variable (V : Ordered P M π I leaving)
include V

theorem record_at (v : liveAt P M π u a r) (ht : t ≤ u.time a) :
    let D := source T ι H
    (D.now r).weight t = (read P M π t a).weight ∧
    (D.now r).owner t = D.tag (read P M π t a) ∧
    (D.now r).reject t = D.marked (read P M π t a) := by
  let l := (List.ofFn a.2).take (u.time a)
  have hl : l.length = u.time a := by simp [l,v.time]
  have hh := (source T ι H).inclusive P M π (blank T ι H) V.stores l r v.state v.positive
    t (ht.trans hl.ge)
  unfold l at hh
  rw [List.take_take,min_eq_left ht] at hh
  exact hh

theorem dated_owner (v : liveAt P M π u a r) (ht : t ≤ u.time a) :
    (((source T ι H).now r).owner t).val ≤ t + 1 := by
  rw [(V.record_at v ht).2.1]
  exact V.earlier v.support (ht.trans v.time)

theorem segment (v : liveAt P M π u a r) (hs : r.data.stage = .work g b E d) :
    ((source T ι H).now r).segment (tagAt r) b := by
  intro j hj i hi
  rw [v.now_time _ V.stores] at hj
  obtain ⟨hb,_,hh⟩ := V.path v hs
  have hb' := hb.trans_le v.time
  constructor
  · intro he
    have hd := V.dated_owner v hj
    rw [he,tagAt,hs] at hd
    change (tag T b).val ≤ j + 1 at hd
    rw [tag_value hb'] at hd
    omega
  · intro hj'
    obtain ⟨-,ho,hr⟩ := V.record_at v hj
    rw [ho]
    rcases hj.eq_or_lt with rfl | hlt
    · rw [show read P M π _ a = _ from v.state]; rfl
    rcases read_cases P M π j a with ⟨q,hq⟩ | ⟨p,hp⟩
    · rw [hq,tagAt,hs]
      exact (hh j hj' hlt q hq).active.2.1
    · rw [hr,Source.marked,hp] at hi
      exact hi.elim

theorem kept (v : liveAt P M π u a r) (hs : r.data.stage = .work g b E d) (i : ι) :
    ¬ ((source T ι H).now r).lost (tagAt r) i ↔ E.keep i := by
  have he : excluded r i ↔ ¬E.keep i := by simp [excluded,hs]
  constructor
  · intro hk
    by_contra hx
    exact hk ((Memory.lost_put _ _ _ _ _ _).mpr (.inr ⟨rfl,he.mpr hx⟩))
  · rintro hk ⟨j,hj,ho,hr⟩
    have hb := (V.segment v hs j hj i hr).mp ho
    rw [v.now_time _ V.stores] at hj
    rw [(V.record_at v hj).2.2] at hr
    rcases hj.eq_or_lt with rfl | hlt
    · rw [show read P M π _ a = _ from v.state] at hr
      exact he.mp hr hk
    rcases read_cases P M π j a with ⟨q,hq⟩ | ⟨p,hp⟩
    · rw [hq] at hr
      exact ((V.path v hs).2.2 j hb hlt q hq).active.2.2 i hk hr
    · rw [Source.marked,hp] at hr
      exact hr.elim

theorem retained (v : liveAt P M π u a r) (hs : r.data.stage = .work g b E d) (i : ι) :
    ((source T ι H).now r).retained b i ↔ E.keep i :=
  (Memory.retained_iff _ _ _ (V.segment v hs) i).trans (V.kept v hs i)

theorem fresh_setup (v : liveAt P M π u a r) (hs : r.data.stage = .setup g) (i : ι) :
    ¬ ((source T ι H).now r).lost (tagAt r) i := by
  have ht := V.before v (by simp [enabled,hs])
  rintro ⟨j,hj,ho,hr⟩
  rw [v.now_time _ V.stores] at hj
  have hd := V.dated_owner v hj
  rw [ho,tagAt,hs,V.time v] at hd
  change (tag T (u.time a)).val ≤ j + 1 at hd
  rw [tag_value ht] at hd
  have he : j = u.time a := by omega
  rw [(V.record_at v hj).2.2,he,show read P M π _ a = _ from v.state] at hr
  change excluded r i at hr
  simp [excluded,hs] at hr

end Ordered

end
end SFM.Prior.Control
