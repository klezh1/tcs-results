module

public import SFM.PriorBoard
public import SFM.InformationCostFirst

/-!
# The public epoch clock on a controller board

A work visit continues the same measurement setup or an earlier work
visit of the same epoch. This local instruction is enough to recover
the birth and extinction stops from the realized public history.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset RestrictionAudit InformationCost Movement Information
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}

def close (leaving : Node T ι H → Prop) (r : Node T ι H) : Prop :=
  ¬enabled r ∨ leaving r

def Continues (leaving : Node T ι H → Prop) (r v : Node T ι H) : Prop :=
  ∀ g b E d, v.data.stage = .work g b E d → ¬leaving r ∧
    ((r.data.stage = .setup g ∧ b = r.data.past.time) ∨
      ∃ E' d', r.data.stage = .work g b E' d' ∧ ∀ i, E.keep i → E'.keep i)

theorem no_work (leaving : Node T ι H → Prop) (r v : Node T ι H)
    (h : ∀ g b E d, v.data.stage ≠ .work g b E d) : Continues leaving r v :=
  fun g b E d he => (h g b E d he).elim

theorem enter_work {leaving : Node T ι H → Prop} {r v : Node T ι H}
    {g : Ground n} {E : Epoch g ι} {d : H g}
    (h : r.data.stage = .setup g) (hn : ¬leaving r)
    (h' : v.data.stage = .work g r.data.past.time E d) : Continues leaving r v := by
  intro g' b' E' d' he
  cases h'.symm.trans he
  exact ⟨hn,.inl ⟨h,rfl⟩⟩

theorem stay_work {leaving : Node T ι H → Prop} {r v : Node T ι H}
    {g : Ground n} {b : ℕ} {E E' : Epoch g ι} {d d' : H g}
    (h : r.data.stage = .work g b E d) (hn : ¬leaving r)
    (h' : v.data.stage = .work g b E' d') (hk : ∀ i, E'.keep i → E.keep i) :
    Continues leaving r v := by
  intro g₂ b₂ E₂ d₂ he
  cases h'.symm.trans he
  exact ⟨hn,.inr ⟨_,_,h,hk⟩⟩

variable {Ω Code A R Y B τ : Type} {S : List (SetAt n) → Type}
    [Fintype ι] [Fintype B]
    (P : Kernels.Problem Ω Code (SetAt n) A R Y S)
    (M : Macro ι (SetAt n) R Y B (Board T ι H) τ S)
    (π : Kernels.Law Ω ι) (I : ℕ → Node T ι H → Prop)
    (leaving : Node T ι H → Prop)

/-- These are local boundary obligations. The clock, tags, and nested
retention assertions are proved from them. -/
structure Ordered : Prop where
  stores : (source T ι H).stores P π.sample M (blank T ι H)
  initial : I 0 (State.initial π (blank T ι H))
  maintains : M.maintains P π.sample False I T
  terminal : ∀ r, I T r → r.positive → ¬ enabled r
  follows : ∀ t < T, ∀ r, I t r → ∀ hr : r.positive, ∀ w : List (Letter R B),
    w.length = (M.offer r hr).length → ((M.offer r hr).finish P π.sample r w).positive →
      Continues leaving r ((M.offer r hr).finish P π.sample r w)

variable [Fintype R]

abbrev clock :=
  (source T ι H).clock P M π (blank T ι H) T enabled (close leaving)

abbrev histories := M.history P π (blank T ι H) T

abbrev read (t : ℕ) (a : Point ι R B T) := M.node P π (blank T ι H) T t a

abbrev liveAt (u : Stop (histories P M π)) (a : Point ι R B T) (r : Node T ι H) :=
  Macro.Ready P M π (blank T ι H) T u a r

theorem births_funded {I : ℕ → Node T ι H → Prop}
    (V : Ordered P M π I leaving) (hd : ∀ t < T, ∀ r, I t r → dated t r) :
    avg (histories P M π).μ (M.total P π (blank T ι H) T billed) ≤
      ∑ e, prob (histories P M π).μ.p ((clock P M π leaving).begun T e) :=
  (source T ι H).starts P M π (blank T ι H) T enabled (close leaving) billed
    V.stores V.initial V.maintains
    (fun t ht r _ hi => bill_unique ht r (hd t ht r hi))

end
end SFM.Prior.Control
