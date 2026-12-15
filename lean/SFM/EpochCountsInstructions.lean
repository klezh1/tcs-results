module
public import SFM.EpochCountsRegisters
public import SFM.PriorBoardPolicy
public import SFM.InformationCostChronology

/-!
# Register instructions at an individual launch

These rules inspect the current node and proposal, and each supported
completion of that proposal. They do not quantify over histories,
stopping times or expected counts. The time stamp on a saved visit is
the time before the pilot starts.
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

abbrev Access (D : Grid s n) (ι : Type) [Fintype ι] (H : Ground n → Type) :=
  ∀ g, H g → Registers s D ι g

def Registers.after (R : Registers s D ι g) (X : ι → SetAt n) (b t : ℕ) (ν : Law ι)
    (E : Epoch g ι) (marking : Prop) :=
  if h : marking ∧ (R.visit t ν E).Good X b then R.mark X b t ν E h.2
  else R.ordinary X b t ν

theorem Registers.after_mark (R : Registers s D ι g) (X : ι → SetAt n) (b t : ℕ) (ν : Law ι)
    (E : Epoch g ι) {marking : Prop} (hm : marking) (h : (R.visit t ν E).Good X b) :
    R.after X b t ν E marking = R.mark X b t ν E h :=
  dite_eq_left (And.intro hm h)

theorem Registers.after_plain (R : Registers s D ι g) (X : ι → SetAt n) (b t : ℕ)
    (ν : Law ι) (E : Epoch g ι) {marking : Prop} (hm : ¬ marking) :
    R.after X b t ν E marking = R.ordinary X b t ν :=
  dite_eq_right (fun h => hm h.1)

theorem Registers.after_μ (R : Registers s D ι g) (X : ι → SetAt n) (b t : ℕ)
    (ν : Law ι) (E : Epoch g ι) (marking : Prop) :
    (R.after X b t ν E marking).frozen.μ = R.frozen.μ := by
  unfold after
  split <;> rfl

theorem Registers.after_ledger (R : Registers s D ι g) (X : ι → SetAt n) (b t : ℕ)
    (ν : Law ι) (E : Epoch g ι) (marking : Prop) :
    (R.after X b t ν E marking).frozen.ledger =
      (R.frozen.ordinary X b t ν).ledger := by
  unfold after
  split <;> rfl

structure Instructions (ρ : Access D ι H) (π : Input n ι) (u : Node T ι H)
    (hu : u.positive) (q : Proposal T ι B H M) : Prop where
  quiet : ¬q.marking → q.installed ≤ 0 ∧ q.reset ≤ 0
  charge : q.marking → ∃ g b E d, u.data.stage = .work g b E d ∧
    let R := ρ g d
    let ν := u.rows hu
    let t := u.data.past.time
    (R.visit t ν E).Good (target π) b ∧
    q.installed ≤ R.installed (target π) b t ν E ∧ q.reset ≤ R.price (target π) b t ν E
  initial : ∀ g, u.data.stage = .setup g → ∀ l, q.supports π u l → ∀ E d,
    (q.finish π u l).data.stage = .work g u.data.past.time E d →
      ρ g d = Registers.start s D g (u.rows hu)
  update : ∀ g b E d, u.data.stage = .work g b E d → ∀ l, q.supports π u l → ∀ E' d',
    (q.finish π u l).data.stage = .work g b E' d' →
      ρ g d' = (ρ g d).after (target π) b u.data.past.time (u.rows hu) E q.marking

variable {ρ : Access D ι H} {π : Input n ι} {u : Node T ι H} {hu : u.positive}
  {q : Proposal T ι B H M} {b : ℕ} {E : Epoch g ι} {d : H g}

theorem Instructions.at_work (h : Instructions ρ π u hu q)
    (he : u.data.stage = .work g b E d) (hm : q.marking) :
    let R := ρ g d
    let ν := u.rows hu
    let t := u.data.past.time
    (R.visit t ν E).Good (target π) b ∧
    q.installed ≤ R.installed (target π) b t ν E ∧ q.reset ≤ R.price (target π) b t ν E := by
  obtain ⟨g',b',E',d',he',hh⟩ := h.charge hm
  cases he.symm.trans he'
  exact hh

namespace Program

def Records (F : Program T ι B H M) (A : Review T ι H) (π : Input n ι) (ρ : Access D ι H) :=
  ∀ t < T, ∀ u, A.invariant s π t u → ∀ hu : u.positive, Instructions ρ π u hu (F u)

end Program
end
end SFM.Prior.Control
