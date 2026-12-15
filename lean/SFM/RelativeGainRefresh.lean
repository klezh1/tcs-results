module
public import SFM.RelativeGainRefreshFee
public import SFM.RelativeGainReceipt
public import SFM.RelativeGainGuarded

/-!
# A charged installation in the live controller

A physical pilot returns a prospective cache. Failed alarms, absent
outputs and exhausted budgets lead to a terminal state. On success
the actual transcript provides the cache for the next work state.
-/

@[expose] public section
namespace SFM.Prior.Control.Refresh
open Finset Budget RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι B : Type} [Fintype ι] [Fintype B]
    {s : Scale} {G : Grid s n} {C : Ground n → Type}
    {A : Task T ι (File s G ι C)} {π : Input n ι} {M : FiniteMenu.Global n}
    {u : Desk T G ι C} {g : Ground n}

abbrev CachePlan (ι B : Type) [Fintype B] (M : FiniteMenu.Global n) (Y : Type) :=
  Plan ι (SetAt n) (Reply M.I) (SetAt n) B (Option Y) (Tape M.I B) M.observation.Label

variable (p : CachePlan ι B M (C g)) (b : ℕ) (E : Epoch g ι) (f : File s G ι C g)
    (hu : u.positive)
    (K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store)
    (h : (f.registers.visit u.data.past.time (u.rows hu) E).Good (target π) b)

local notation "amount" => (fee π b u.data.past.time (u.rows hu) E f)
local notation "fresh" => (f.afterTest π b u.data.past.time (u.rows hu) E K h)
local notation "resultAt" => (p.finish (M.observation.exactProblem IsSubmodular) π.sample u)

def updated (c : C g) : File s G ι C g := {fresh with cache := some c}

def close (l : Tape M.I B) (v : State ι (SetAt n) (Tape M.I B)) : Board T ι (File s G ι C) :=
  { u.data with
      posted := posted u + amount
      stage := if p.passes u l ∧ posted u + amount < s.p 63999968 then
        (p.close l v).elim .failed (fun c => .work g b E (updated b E f hu K h c))
      else .failed }

def proposal : Proposal T ι B (File s G ι C) M.observation where
  plan := ⟨p.remaining,p.pilot,p.localState,close p b E f hu K h⟩
  installed := f.registers.installed (target π) b u.data.past.time (u.rows hu) E
  reset := f.registers.price (target π) b u.data.past.time (u.rows hu) E
  alarm _ l := ¬p.passes u l
  marking := True
  sweeping := True

structure Offer : Prop where
  length : p.length ≤ n^50
  alarm : RelativeGain.Guard.rejection (M.observation.exactProblem IsSubmodular) π.sample
    p (repack u none) hu ≤ failure n
  calls : ∀ l, l.length = p.length → (resultAt l).positive →
    (p.calls u l : ℝ) ≤ amount + reserved f
  success : ∀ l, l.length = p.length → (resultAt l).positive → p.passes u l →
    ∃ c, (resultAt l).data = some c

local notation "q₀" => (proposal p b E f hu K h)
variable (l : Tape M.I B)
local notation "v₀" => (Proposal.finish q₀ π u l)

theorem post : posted v₀ = posted u + amount := rfl

theorem branch : (v₀).data.stage = if p.passes u l ∧ posted u + amount < s.p 63999968 then
    (resultAt l).data.elim .failed (fun c => .work g b E (updated b E f hu K h c))
    else .failed := rfl

theorem paid : (v₀).paid = (resultAt l).paid := rfl

theorem weight : (v₀).weight = (resultAt l).weight := rfl

theorem price (hs : u.data.stage = .work g b E f) : (q₀).price s u = amount := by
  have hb : ¬begins u := by simp [begins,hs]
  simp [proposal, Proposal.price, billed, Movement.flag, hb, fee]

theorem balance (hp : Offer (π := π) p b E f hu)
    (hc : (u.paid.length : ℝ) + reserved f ≤ posted u)
    (hl : (q₀).supports π u l) : ((v₀).paid.length : ℝ) ≤ posted v₀ := by
  have hpay := hp.calls l hl.1 hl.2
  rw [post, (q₀).paid, Nat.cast_add]
  change (u.paid.length : ℝ) + (p.calls u l : ℝ) ≤ _
  rw [add_comm amount] at hpay
  exact (add_le_add_right hpay _).trans ((add_assoc _ _ _).symm.trans_le (add_le_add_left hc _))

end
end SFM.Prior.Control.Refresh
