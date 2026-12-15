module

public import SFM.FilterBoard
public import SFM.FilterSlotRules

/-!
# One setup fiber of the board trajectory

This is a stopped ordinary law, before any observation from the setup
proposal. The time and ground carried by every later work state are
identified from the public birth tag, including along branches that
disagree with the supported path used to name the setup.
-/

@[expose] public section
namespace SFM.Prior.Control.Program
open Finset Budget RestrictionAudit InformationCost Information Movement Resample
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}
    {I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J}
    (F : Program T ι B H M) (π : Input n ι) (e : Tag T)

abbrev log := (source T ι H).log (P M) (F.run π) π (blank T ι H)

abbrev checks := (source T ι H).checked (P M) (F.run π) π (blank T ι H) T enabled
  (fun u => (F u).first) e

abbrev issued := (F.run π).readAt (P M) π (blank T ι H) T none
  (fun r => if tagAt r = e then (F r).merging else none)

structure Slice where
  base : World ι I B T
  node : Node T ι H
  ground : Ground n
  ready : liveAt (P M) (F.run π) π ((F.calendar π).entry T e) base node
  setup : node.data.stage = .setup ground

variable {F π e} {s : Scale} {A : Review T ι H}
    {x : World ι I B T} {i j t : ℕ} {r u : Node T ι H}
    {g : Ground n} {b : ℕ} {E : Epoch g ι} {d : H g}

theorem issued_at (v : F.At π x t r) :
    F.issued π e t x = if tagAt r = e then (F r).merging else none :=
  read_at _ _ v.state

theorem checks_at (v : F.At π x t r) :
    F.checks π e t x ↔ t < T ∧ enabled r ∧ tagAt r = e ∧ (F r).first :=
  and_congr Iff.rfl (iff_of_eq (read_at _ _ v.state))

theorem issue_ready (hx : 0 < (F.paths π).μ.p x) (ht : t < T)
    {q} (h : F.issued π e t x = some q) :
    ∃ r, F.At π x t r ∧ tagAt r = e ∧ (F r).merging = some q := by
  rcases read_cases (P M) (F.run π) π t x with ⟨r,hr⟩ | ⟨p,hp⟩
  · have v : F.At π x t r := ⟨hx,ht.le,hr⟩
    rw [issued_at v] at h
    split at h
    · exact ⟨r,v,by assumption,h⟩
    · contradiction
  · unfold read at hp
    simp [issued,Macro.readAt,hp] at h

theorem Adjacent.source (h : F.Adjacent π x i j r u) (V : F.Valid A s π)
    (hs : u.data.stage = .work g b E d) :
    (i = b ∧ r.data.past.time = i ∧ r.data.stage = .setup g) ∨
      i > b ∧ ∃ E' d', r.data.stage = .work g b E' d' := by
  obtain ⟨w,hw,rfl,_⟩ := h.word
  have hi := h.later.trans_le h.last.time
  have hh := V.offer _ hi r (h.first.invariant V.start.1 V.maintains) h.first.positive
  rcases ((hh.after w hw).nested g b E d hs).2 with ⟨hg,hb⟩|⟨E',d',hr,_⟩
  · have ht : r.data.past.time = i := V.ordered.time h.first
    exact .inl ⟨ht.symm.trans hb.symm,ht,hg⟩
  · exact .inr ⟨(V.ordered.path h.first hr).1,E',d',hr⟩

namespace Slice
variable (S : F.Slice π e)

abbrev time := ((F.calendar π).entry T e).time S.base

abbrev law := startLaw ((F.calendar π).entry T e) S.ready.support

abbrev timeline := (source T ι H).timeline (bits (target π)) n
  ((F.calendar π).entry T e) S.ready.support e (fun u => (F u).sweeping)

theorem positive (hx : 0 < S.law.p x) : 0 < (F.paths π).μ.p x :=
  (branch_support _ S.ready.support hx).1

theorem same_time (hx : 0 < S.law.p x) :
    ((F.calendar π).entry T e).time x = S.time :=
  congrArg Prod.fst (branch_support _ S.ready.support hx).2

theorem at_birth (hx : 0 < S.law.p x) : F.At π x S.time S.node := by
  have h := (S.ready.same hx).state
  rw [S.same_time hx] at h
  exact ⟨S.positive hx,S.ready.time,h⟩

theorem same_work (V : F.Valid A s π) (hx : 0 < S.law.p x) (v : F.At π x t r)
    (hr : tagAt r = e) (hs : r.data.stage = .work g b E d) :
    b = S.time ∧ g = S.ground := by
  have hh : tag T b = e := by rw [tagAt,hs] at hr; exact hr
  have ht : ((F.calendar π).entry T (tag T b)).time x = b :=
    (V.ordered.work_at v hs).2.1
  rw [hh, S.same_time hx] at ht
  obtain ⟨q,hq,hq'⟩ := (V.ordered.path v hs).2.1
  rw [← ht] at hq
  obtain rfl := Macro.start_inj (hq.symm.trans (S.at_birth hx).state)
  exact ⟨ht.symm,Stage.setup.inj (hq'.symm.trans S.setup)⟩

theorem tag (V : F.Valid A s π) : tag T S.time = e := by
  have he : enabled S.node := by simp [enabled,S.setup]
  have hh := ((F.calendar π).entry_spec T e S.base).resolve_right
    (V.ordered.before S.ready he).ne
  rw [slot_at _ S.ready.state he] at hh
  have ht := Option.some.inj hh
  rw [tagAt,S.setup,V.ordered.time S.ready] at ht
  exact ht

theorem awake (v : F.At π x t r) :
    S.timeline.awake t x ↔ S.time ≤ t ∧ tagAt r = e ∧ (F r).sweeping :=
  and_congr Iff.rfl (iff_of_eq (read_at _ _ v.state))

theorem kept (V : F.Valid A s π) (v : F.At π x t r) (hr : tagAt r = e)
    (hs : r.data.stage = .work g b E d) :
    S.timeline.keep t x ↔ E.keep x.1 := by
  have hk := v.unremoved_iff (source T ι H) V.ordered.stores e
  have hh := V.ordered.kept v hs x.1
  rw [hr] at hh
  exact hk.trans hh

theorem start :
    S.timeline.frame S.time x = FilterSweep.start (Index n) n := by
  suffices h : ∀ t ≤ S.time, S.timeline.frame t x = FilterSweep.start (Index n) n from
    h _ le_rfl
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [FilterSweep.Timeline.frame_next, ite_eq_right (show ¬S.timeline.awake t x
      from fun h => (Nat.not_le_of_gt ht) h.1)]
    exact ih (by omega)

theorem skip (h : F.Adjacent π x i j r u) :
    S.timeline.frame j x = S.timeline.frame (i+1) x := by
  suffices hh : ∀ t, i+1 ≤ t → t ≤ j →
      S.timeline.frame t x = S.timeline.frame (i+1) x from hh j h.later le_rfl
  intro t hi hj
  induction t,hi using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    obtain ⟨p,hp⟩ := h.busy k hk hj
    have hn : ¬S.timeline.awake k x := by
      intro haw
      have ha := haw.2
      unfold atTime read at hp
      simp [Macro.readAt,hp] at ha
    rw [FilterSweep.Timeline.frame_next,ite_eq_right hn]
    exact ih (by omega)

end Slice
end
end SFM.Prior.Control.Program
