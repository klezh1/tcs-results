module
public import SFM.EpochCountsInstructions
public import SFM.InformationCostBoardGuard

/-!
# Local reasons for ending an epoch

The rule is only needed for successors with positive dimension. A
failed guard, an exhausted budget and a returned solution have zero
dimension. A work successor is already handled by the nesting rule.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement Resample RestrictionAudit
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι I J B : Type} [Fintype ι] [Fintype B]
  {H : Ground n → Type} {g : Ground n} {s : Scale} {D : Grid s n}
  {M : Kernels.Menu (SetAt n) I J}

def Registers.aged (R : Registers s D ι g) (X : ι → SetAt n) (ν : Law ι) :=
  ¬ ∀ i j, i ≠ j →
    |distance ν X (g.origin i) (g.origin j) -
      distance R.frozen.μ X (g.origin i) (g.origin j)| ≤
    s.p (-4) * distance R.frozen.μ X (g.origin i) (g.origin j)

def Registers.breaks (R : Registers s D ι g) (X : ι → SetAt n) (b t : ℕ)
    (ν : Law ι) (E : Epoch g ι) (marking : Prop) :=
  R.aged X ν ∨ ¬E.admitted ν s ∨ ¬ ((R.visit t ν E).stack X b).Live t ∨
    (marking ∧ s.p 2240000 < ((R.visit t ν E).marks X b).card)

def Restart (ρ : Access D ι H) (π : Input n ι) (u : Node T ι H)
    (hu : u.positive) (q : Proposal T ι B H M) :=
  ∀ l, q.supports π u l → enabled u → 0 < dimension (q.finish π u l) →
    check (q.finish π u l) ∨ (q.leaving ∧ ∃ g b E d, u.data.stage = .work g b E d ∧
      (q.permanent ∨ (ρ g d).breaks (target π) b u.data.past.time (u.rows hu) E q.marking))

def Program.Restarts (F : Program T ι B H M) (A : Review T ι H) (π : Input n ι)
    (ρ : Access D ι H) :=
  ∀ t < T, ∀ u, A.invariant s π t u → ∀ hu : u.positive, Restart ρ π u hu (F u)

theorem Restart.terminal {ρ : Access D ι H} {π : Input n ι} {u : Node T ι H}
    {hu : u.positive} {q : Proposal T ι B H M}
    (h : ∀ l, q.supports π u l → stopped (q.finish π u l)) : Restart ρ π u hu q := by
  intro l hl _ hd
  have ht := h l hl
  generalize q.finish π u l = v at ht hd
  unfold stopped at ht
  unfold dimension at hd
  cases he : v.data.stage <;> simp [he] at ht hd

theorem Restart.disabled {ρ : Access D ι H} {π : Input n ι} {u : Node T ι H}
    {hu : u.positive} {q : Proposal T ι B H M}
    (h : ¬enabled u) : Restart ρ π u hu q :=
  fun _ _ he => (h he).elim

theorem Restart.stays {ρ : Access D ι H} {π : Input n ι} {u : Node T ι H}
    {hu : u.positive} {q : Proposal T ι B H M}
    (h : ∀ l, q.supports π u l → check (q.finish π u l) ∨ stopped (q.finish π u l)) :
    Restart ρ π u hu q := by
  intro l hl _ hd
  rcases h l hl with h|ht
  · exact Or.inl h
  generalize q.finish π u l = v at ht hd
  unfold stopped at ht
  unfold dimension at hd
  cases he : v.data.stage <;> simp [he] at ht hd

end
end SFM.Prior.Control
