module

public import SFM.InformationCostPath

/-!
# Exact entry and exit stops for the public controller

The ticket of a setup is fresh. Every work state witnesses a prior
setup and a single uninterrupted public interval, whose final tick
includes the last work state before the next batch is launched.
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

theorem slot_at (leaving : Node T ι H → Prop) (hr : read P M π t a = Macro.start r)
    (h : enabled r) :
    (clock P M π leaving).slot t a = some (tagAt r) := by
  change M.readAt P π (blank T ι H) T none ((source T ι H).ticket enabled) t a = _
  rw [read_at _ _ hr]
  exact ite_eq_left h

theorem closing (leaving : Node T ι H → Prop) (hr : read P M π t a = Macro.start r) :
    (clock P M π leaving).close t a ↔ ¬ enabled r ∨ leaving r :=
  iff_of_eq (read_at False (close leaving) hr)

namespace Ordered
variable (V : Ordered P M π I leaving)
include V

theorem setup_at (v : liveAt P M π u a r) (hs : r.data.stage = .setup g) :
    let K := clock P M π leaving
    K.begun T (tag T (u.time a)) a ∧
    (K.entry T (tag T (u.time a))).time a = u.time a := by
  let K := clock P M π leaving
  have h : enabled r := by simp [enabled,hs]
  have ht := V.before v h
  have hh : K.slot (u.time a) a = some (tag T (u.time a)) := by
    rw [slot_at leaving v.state h, tagAt, hs, V.time v]
  refine ⟨(K.begun_iff _ _ _).mpr ⟨_,v.time,hh⟩, K.start_at _ _ hh v.time ?_⟩
  intro j hj he
  have hj' := V.earlier v.support (hj.le.trans v.time)
  have he' : (source T ι H).tag (read P M π j a) = tag T (u.time a) :=
    (source T ι H).owner_at P M π (blank T ι H) T enabled (close leaving) he
  rw [he',tag_value ht] at hj'
  omega

theorem begun (e : Tag T) (ha : 0 < (histories P M π).μ.p a)
    (hb : (clock P M π leaving).begun T e a) :
    let u := (clock P M π leaving).entry T e
    ∃ q g, liveAt P M π u a q ∧ q.data.stage = .setup g ∧ e = tag T (u.time a) := by
  let K := clock P M π leaving
  let u := K.entry T e
  obtain ⟨q,v,hen,he⟩ :=
    (source T ι H).born P M π (blank T ι H) T enabled (close leaving) e ha hb
  change liveAt P M π u a q at v
  change tagAt q = e at he
  unfold tagAt at he
  cases hs : q.data.stage with
  | setup g =>
    refine ⟨q,g,v,hs,?_⟩
    rw [hs,V.time v] at he
    exact he.symm
  | work g b E d =>
    obtain ⟨hlt,⟨q',hq',hs'⟩,_⟩ := V.path v hs
    have v' : liveAt P M π (instant P M π b) a q' :=
      ⟨ha,hlt.le.trans v.time,hq'⟩
    have ht : (K.entry T (tag T b)).time a = b := (V.setup_at v' hs').2
    rw [hs] at he
    change tag T b = e at he
    rw [he] at ht
    exact (hlt.ne ht.symm).elim
  | _ => simp [enabled,hs] at hen

theorem work_at (v : liveAt P M π u a r) (hs : r.data.stage = .work g b E d) :
    let K := clock P M π leaving
    K.begun T (tag T b) a ∧ (K.entry T (tag T b)).time a = b ∧
    u.time a ≤ (K.exit T (tag T b)).time a ∧
    ((K.exit T (tag T b)).time a = u.time a ↔ leaving r) := by
  let K := clock P M π leaving
  obtain ⟨hlt,⟨q,hq,hq'⟩,hp⟩ := V.path v hs
  have v' : liveAt P M π (instant P M π b) a q :=
    ⟨v.support,hlt.le.trans v.time,hq⟩
  have hh : K.begun T (tag T b) a ∧ (K.entry T (tag T b)).time a = b :=
    V.setup_at v' hq'
  have hx : u.time a ≤ (K.exit T (tag T b)).time a := by
    refine K.before_exit _ _ v.time ?_
    intro j hj hj'
    rw [hh.2] at hj
    rcases read_cases P M π j a with ⟨w,hw⟩ | ⟨p,hbusy⟩
    · have hprior := hp j hj hj' w hw
      obtain ⟨hact,htag,_⟩ := hprior.active
      rw [closing leaving hw,slot_at leaving hw hact,htag]
      exact ⟨not_or.mpr ⟨not_not.mpr hact,hprior.1⟩,fun _ h => (Option.some.inj h).symm⟩
    · change ¬M.readAt P π (blank T ι H) T False (close leaving) j a ∧
        ∀ f, M.readAt P π (blank T ι H) T none ((source T ι H).ticket enabled) j a = some f →
          f = tag T b
      unfold read at hbusy
      simp [Macro.readAt,hbusy]
  have hact : enabled r := by simp [enabled,hs]
  refine ⟨hh.1,hh.2,hx,?_⟩
  constructor
  · intro he
    have hd := (K.exit_spec T (tag T b) a).2
    rw [he,closing leaving v.state,slot_at leaving v.state hact] at hd
    rcases hd with h | ⟨f,hf,hne⟩ | ht
    · exact h.resolve_left (not_not.mpr hact)
    · rw [tagAt,hs] at hf
      exact (hne (Option.some.inj hf).symm).elim
    · exact ((V.before v hact).ne ht).elim
  · intro he
    exact le_antisymm (K.exit_le _ _
      ⟨hh.2.le.trans hlt.le,.inl ((closing leaving v.state).mpr (.inr he))⟩) hx

end Ordered

end
end SFM.Prior.Control

