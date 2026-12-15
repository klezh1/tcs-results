module

public import SFM.FilterBoard
public import SFM.PriorPassive

/-!
# Local filter checks outside conditional graph sweeps

Only the ordinary data at the launch and at a completed proposal are
used. Between the setup and the first quiet visit the pending bit may
remain true. After that decision, continuations must keep it false.
-/

@[expose] public section
namespace SFM.Prior.Control.FilterAccess
open Finset Budget RestrictionAudit InformationCost Movement Resample
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}
    {I J B : Type} [Fintype ι] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J}
    {D : FilterAccess ι H} {s : Scale} {π : Input n ι}
    {forecast : Node T ι H → ι → Prop}
    {u v : Node T ι H} {hu : u.positive} {q : Proposal T ι B H M}
    {g : Ground n} {b : ℕ} {E : Epoch g ι} {d : H g}

/-- Any state that leaves work and does not enter a new work state. -/
def Idle (v : Node T ι H) := ∀ g b E d, v.data.stage ≠ .work g b E d

def Blank (q : Proposal T ι B H M) := ¬q.sweeping ∧ q.merging = none ∧ ¬q.first

def Free (D : FilterAccess ι H) (u : Node T ι H) :=
  ∀ g b E d, u.data.stage = .work g b E d → ¬D.due d

theorem Idle.free (h : Idle u) : D.Free u := fun g b E d hs => (h g b E d hs).elim

theorem Blank.launch (h : Blank q) (hd : D.Free u) : D.Launch s π u hu q where
  work a := (not_or.mpr ⟨h.1,not_or.mpr ⟨not_not.mpr h.2.1,h.2.2⟩⟩ a).elim
  first _ _ _ _ _ hf := (h.2.2 hf).elim
  required g b E d hs hp := (hd g b E d hs hp).elim
  cheap _ _ _ _ _ _ hm := by rw [h.2.1] at hm; cases hm

theorem Idle.after (h : Idle v) (hq : q.merging = none) :
    D.After s π forecast u hu q v where
  enter g E d _ hs := (h g _ E d hs).elim
  move _ _ _ _ _ _ hm := by rw [hq] at hm; cases hm
  stay g b _ _ E d _ hs := (h g b E d hs).elim
  remove g b _ _ E d _ hs := (h g b E d hs).elim

theorem inactive (h : Blank q) (hd : D.Free u)
    (hnext : ∀ w, q.supports π u w → Idle (q.finish π u w)) :
    D.Local s π forecast u hu q :=
  ⟨h.launch hd,fun w hw => (hnext w hw).after h.2.1⟩

theorem enter (h : Blank q) (hs : u.data.stage = .setup g)
    (hnext : ∀ w, q.supports π u w → Idle (q.finish π u w) ∨
      ∃ E : Epoch g ι, ∃ d, (q.finish π u w).data.stage = .work g u.data.past.time E d ∧
        D.prior d = u.rows hu ∧ D.store d = FilterSweep.start (Index n) n ∧ ∀ i, E.keep i) :
    D.Local s π forecast u hu q := by
  have hi : Idle u := fun _ _ _ _ he => by rw [hs] at he; cases he
  refine ⟨h.launch hi.free, fun w hw => ?_⟩
  rcases hnext w hw with h'|⟨E,d,he,hd⟩
  · exact h'.after h.2.1
  refine ⟨?_,fun _ _ _ _ h' => (hi _ _ _ _ h').elim,
    fun _ _ _ _ _ _ h' => (hi _ _ _ _ h').elim,fun _ _ _ _ _ _ h' => (hi _ _ _ _ h').elim⟩
  intro g' E' d' hs' he'
  cases hs.symm.trans hs'
  cases he.symm.trans he'
  exact hd

theorem ordinary (hs : u.data.stage = .work g b E d) (hd : ¬D.due d)
    (hw : ¬q.sweeping) (hm : q.merging = none) (hf : q.first → D.pending d)
    (hnext : ∀ w, q.supports π u w → Idle (q.finish π u w) ∨
      ∃ E' : Epoch g ι, ∃ d', (q.finish π u w).data.stage = .work g b E' d' ∧
        D.prior d' = D.prior d ∧ D.store d' = D.store d ∧ E'.live = E.live ∧
        (D.pending d' → D.pending d ∧ ¬q.first) ∧
        ∀ i, E.keep i → ¬E'.keep i → q.first ∧ forecast u i) :
    D.Local s π forecast u hu q := by
  refine ⟨⟨fun _ => ⟨_,_,_,_,hs⟩, ?_, ?_, ?_⟩, fun w hh => ?_⟩
  · intro _ _ _ _ he
    cases hs.symm.trans he
    exact hf
  · intro _ _ _ _ he
    cases hs.symm.trans he
    exact fun h => (hd h).elim
  · intro _ _ _ _ _ _ he
    rw [hm] at he
    cases he
  rcases hnext w hh with hi|⟨E',d',he,h₁,h₂,h₃,h₄,h₅⟩
  · exact hi.after hm
  refine ⟨?_,?_,?_,?_⟩
  · intro _ _ _ h
    cases hs.symm.trans h
  · intro _ _ _ _ _ _ h
    rw [hm] at h
    cases h
  · intro _ _ _ _ _ _ h h'
    cases hs.symm.trans h
    cases he.symm.trans h'
    rw [hm,next,ite_eq_right hw]
    exact ⟨h₁,h₂,h₃,h₄⟩
  · intro _ _ _ _ _ _ h h'
    cases hs.symm.trans h
    cases he.symm.trans h'
    exact fun i ha hn => .inl (h₅ i ha hn)

theorem unchanged (hs : u.data.stage = .work g b E d) (hd : ¬D.due d) (h : Blank q)
    (hnext : ∀ w, q.supports π u w → Idle (q.finish π u w) ∨
      ∃ d', (q.finish π u w).data.stage = .work g b E d' ∧
        D.prior d' = D.prior d ∧ D.store d' = D.store d ∧ (D.pending d' → D.pending d)) :
    D.Local s π forecast u hu q := by
  refine ordinary hs hd h.1 h.2.1 (fun hh => (h.2.2 hh).elim) ?_
  intro w hw
  rcases hnext w hw with hi|⟨d',hd',h₁,h₂,h₃⟩
  · exact .inl hi
  exact .inr ⟨E,d',hd',h₁,h₂,rfl,fun hp => ⟨h₃ hp,h.2.2⟩,fun _ h h' => (h' h).elim⟩

theorem first (hs : u.data.stage = .work g b E d) (hd : ¬D.due d)
    (hw : ¬q.sweeping) (hm : q.merging = none) (hf : q.first) (hp : D.pending d)
    {d' : H g} (hn : ¬D.pending d')
    (hμ : D.prior d' = D.prior d) (hst : D.store d' = D.store d)
    (hq : Silent u (.work g b (E.shrink (fun i => ¬forecast u i)) d') q) :
    D.Local s π forecast u hu q := by
  refine ordinary hs hd hw hm (fun _ => hp) ?_
  intro w h
  exact .inr ⟨_,d',(hq.update hu h).stage,hμ,hst,rfl,fun h' => (hn h').elim,
    fun i hi he => ⟨hf, not_not.mp fun h' => he ⟨hi,h'⟩⟩⟩

end
end SFM.Prior.Control.FilterAccess
