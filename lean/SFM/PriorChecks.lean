module

public import SFM.PriorOrdinaryEntry

/-!
# The two ordinary virtual checks

A single check either releases a smaller ground set, or certifies all
the ordinary graph constraints registered so far. The actual permanent
move is applied only to the posterior of the passing branch.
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

variable {g' : Ground n} {ok : ι → Bool} {perm : Prop}

def examine (u : Node T ι H) (g' : Ground n) (ok : ι → Bool) (perm : Prop) :
    Proposal T ι B H M where
  plan := Plan.single u (.check ok) [] ∅ fun w _ =>
    {u.data with stage := if w = [.inr (.inl true)] then .openGround g' else .failed}
  permanent := perm
  leaving := True

namespace examine
local notation "p" => (examine (B := B) (M := M) u g' ok perm)
local notation "v" => (Proposal.finish p π u l)

omit [Fintype ι] in
theorem first :
    (p).plan.first u = .check ok := Plan.single_first _ _ _ _ _

theorem next (hu : u.positive) (hl : (p).supports π u l) :
    ((p).plan.passes u l ∧ (v).data.stage = .openGround g' ∧
      ∀ i, 0 < (v).weight i → 0 < u.weight i ∧ ok i = true) ∨
    (¬(p).plan.passes u l ∧ (v).data.stage = .failed) := by
  have h₁ : l.length = 1 := hl.1
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp h₁
  let d : Decision ι (SetAt n) (Reply I) B (Board T ι H) M.Label u :=
    ⟨.check ok,fun _ => u.data⟩
  have he (i : ι) : ((p).finish π u [e]).weight i =
      u.weight i * (Action.check (S := M.Label) (h := u.paid) ok).prob
        (Program.P M) π.sample i e := by
    change ((p).plan.last (Program.P M) π.sample u [e]).weight i = _
    rw [Plan.last_one]
    change u.weight i * ((p).plan.first u).prob (Program.P M) π.sample i e = _
    rw [first]
  have hp : (d.advance (Program.P M) π.sample e).positive := by
    have hh := hl.2
    have hw : ((p).finish π u [e]).weight =
        (d.advance (Program.P M) π.sample e).weight := funext he
    rw [State.positive,State.mass,hw] at hh
    exact hh
  obtain ⟨_,i,_,hi⟩ := d.parent (Program.P M) π e hu.1 hp
  rw [Plan.passes_cons (Program.P M) π.sample,first]
  rcases e with r | b | b
  · simp [d,Action.prob] at hi
  · cases b
    · right
      refine ⟨by simp [Action.keep],?_⟩
      simp [Proposal.finish,Proposal.main,Source.attach,Plan.finish,repack,write,
        examine,Plan.single]
    · left
      refine ⟨⟨rfl,trivial⟩,?_,?_⟩
      · simp [Proposal.finish,Proposal.main,Source.attach,Plan.finish,repack,write,
          examine,Plan.single]
      · intro j hj
        rw [he] at hj
        by_cases h : ok j = true
        · exact ⟨by simpa [Action.prob,h] using hj,h⟩
        · simp [Action.prob,h] at hj
  · simp [d,Action.prob] at hi

theorem unchanged (hl : (p).supports π u l) :
    posted (v) = posted u ∧ (v).paid = u.paid := by
  refine ⟨rfl,?_⟩
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 from hl.1)
  change ((p).plan.last (Program.P M) π.sample u [e]).paid = _
  rw [Plan.last_one]
  change ((p).plan.first u).paid = _
  rw [first]
  rfl

omit [Fintype ι] in
theorem price (s : Scale) (hb : ¬begins u) : (p).price s u = 0 := by
  simp [Proposal.price,examine,billed,flag,hb]

end examine

end
end SFM.Prior.Control
