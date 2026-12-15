module

public import SFM.PriorChecksValid

/-!
# Selection and implementation of the ordinary checks

A permanent identification takes priority even during an epoch. A
successful move discards the temporary data instead of transferring
them to a different ground set. A graph check is used only outside
an epoch, when its failure predicate has positive ordinary mass.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}

variable {I J B : Type} [Fintype ι] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J}

variable {s : Scale} {π : Input n ι} {u : Node T ι H} {A : Review T ι H}
    {q : Proposal T ι B H M}

variable {D : Task T ι H} {g : Ground n} {t : ℕ} {l : Tape I B}

def identify (π : Input n ι) (u : Node T ι H) (m : Ground.Move g) : Proposal T ι B H M :=
  examine u m.next (fun i => decide (m.agrees (target π i))) True

def inspect (s : Scale) (π : Input n ι) (u : Node T ι H) (g : Ground n) :
    Proposal T ι B H M :=
  examine u g (fun i => decide
    (¬FilterBirth.atNode (bits (target π)) Sum.inl s n (source T ι H) u i)) False

def member (u : Node T ι H) (g : Ground n) : Prop :=
  u.data.stage = .openGround g ∨ ∃ b E d, u.data.stage = .work g b E d

theorem active_facts (h : member u g) (hz : Legal s π u) :
    ¬stopped u ∧ ¬begins u ∧ dimension u = g.size ∧ g.Valid u.weight (target π) := by
  rcases h with h|⟨b,E,d,h⟩
  · exact ⟨by simp [stopped,h],by simp [begins,h],by simp [dimension,h],
      hz.retained g (.inl h)⟩
  · exact ⟨by simp [stopped,h],by simp [begins,h],by simp [dimension,h],
      (hz.work g b E d h).2.1⟩

variable [Fintype I]

theorem contract (hi : (D.review s π).invariant s π t u) (hu : u.positive)
    (ha : member u g) (m : Ground.Move g)
    (hd : distance (u.rows hu) (target π) (g.origin m.first) (g.origin m.second)
      < s.p (-32000032)) :
    Correct (D.review s π) s π u hu (identify (M := M) (B := B) π u m) := by
  obtain ⟨ho,hb,hc,hg⟩ := active_facts ha hi.1.2.1
  unfold identify
  refine ⟨examine.admissible _ hu (fun _ => ⟨g,m,hd,?_⟩) (fun _ _ he => he trivial),?_⟩
  · rw [examine.first]
    rfl
  intro l hl
  refine examine.accepted hi hu ho hb ?_ ?_ hl ?_
  · simpa [hc] using m.next_size.le
  · intro i h h'
    exact m.keep (hg i h) (of_decide_eq_true h')
  · intro _ h'
    rcases ha with h|⟨b,E,d,h⟩
    · exact D.merge (s := s) (π := π) h h' m.smaller
    · exact D.leave (s := s) (π := π) h h'

theorem survey (hi : (D.review s π).invariant s π t u) (hu : u.positive)
    (h : u.data.stage = .openGround g) (ha : Task.flags s π u) :
    Correct (D.review s π) s π u hu (inspect (M := M) (B := B) s π u g) := by
  obtain ⟨ho,hb,hc,hg⟩ := active_facts (.inl h : member u g) hi.1.2.1
  unfold inspect
  refine ⟨examine.admissible _ hu (fun f => f.elim) ?_,?_⟩
  · intro i he _
    simp [he]
  intro l hl
  refine examine.accepted hi hu ho hb (by simp [hc]) (fun i h _ => hg i h) hl ?_
  intro hk he
  let p := inspect (M := M) (B := B) s π u g
  let v := p.finish π u l
  have hn := D.hn
  have hd : Task.survey s π v < Task.survey s π u := by
    apply Guard.finish_lt (D := source T ι H) (r := u) (bits (target π)) Sum.inl s n
      (Program.P M) π.sample (p.main π u) l hn (by simp [Index]; omega)
      hl.1 (p.past π u l) ha rfl _ hk
    change p.plan.first u = _
    unfold p inspect
    rw [examine.first]
    rfl
  change D.rating s π v < D.rating s π u
  change v.data.stage = _ at he
  simp only [Task.rating,h,he,Task.openRank]
  omega

end
end SFM.Prior.Control
