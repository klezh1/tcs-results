module

public import SFM.FilterAdjacent
public import SFM.FilterHeight
public import SFM.InformationCostKept

/-!
# Local board conditions for an epoch's filter

The controller need only describe the four visible registers of its
chosen data, the current decision and the effects of that decision.
No later strategy or posterior occurs in these conditions. In particular
the initial exclusion is priced on the pre-deletion visit.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget RestrictionAudit InformationCost Movement Resample
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}
    {I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J}

/-- A pending setup has not yet processed its first quiet decision.
A due visit must perform a graph sweep or a conditional identification. -/
structure FilterAccess (ι : Type) [Fintype ι] (H : Ground n → Type) where
  prior : ∀ {g}, H g → Law ι
  store : ∀ {g}, H g → FilterSweep.Store (Index n) n
  pending : ∀ {g}, H g → Prop
  due : ∀ {g}, H g → Prop

namespace FilterAccess
variable (D : FilterAccess ι H) (s : Scale) (π : Input n ι)
    (forecast : Node T ι H → ι → Prop)
    (u : Node T ι H) (hu : u.positive) (q : Proposal T ι B H M)

structure Launch : Prop where
  work : q.sweeping ∨ q.merging ≠ none ∨ q.first →
    ∃ g b E d, u.data.stage = .work g b E d
  first : ∀ g b E d, u.data.stage = .work g b E d → q.first → D.pending d
  required : ∀ g b E d, u.data.stage = .work g b E d → D.due d →
    q.sweeping ∨ q.merging ≠ none
  cheap : ∀ g b E d, u.data.stage = .work g b E d → ∀ e, q.merging = some e →
    E.admitted (u.rows hu) s ∧
      gap E.keep (bits (target π) e.1) (bits (target π) e.2) (u.rows hu).p /
        prob (u.rows hu).p E.keep ≤ s.p (-32000064)

def next {g : Ground n} (E : Epoch g ι) (d : H g) :=
  if q.sweeping then FilterSweep.Control.graph (target π) (D.prior d) (u.rows hu) E (D.store d)
  else D.store d

structure After (v : Node T ι H) : Prop where
  enter : ∀ g E d, u.data.stage = .setup g →
    v.data.stage = .work g u.data.past.time E d →
    D.prior d = u.rows hu ∧ D.store d = FilterSweep.start (Index n) n ∧ ∀ i, E.keep i
  move : ∀ g b E d, u.data.stage = .work g b E d → ∀ e, q.merging = some e →
    q.plan.length = 1 ∧ ∃ E' d', v.data.stage = .work g b E' d' ∧ D.due d' ∧
      ∀ i, E'.keep i → bits (target π) e.1 i = bits (target π) e.2 i
  stay : ∀ g b E d E' d', u.data.stage = .work g b E d →
    v.data.stage = .work g b E' d' →
    D.prior d' = D.prior d ∧ D.store d' = D.next π u hu q E d ∧
    g.emits E.live E'.live q.merging ∧ (D.pending d' → D.pending d ∧ ¬q.first)
  remove : ∀ g b E d E' d', u.data.stage = .work g b E d →
    v.data.stage = .work g b E' d' → ∀ i, E.keep i → ¬E'.keep i →
    (q.first ∧ forecast u i) ∨ q.plan.length = 1 ∧
      ((∃ e, q.merging = some e ∧ FilterEpoch.split (bits (target π)) e i) ∨
      q.sweeping ∧ ¬FilterSweep.within (bits (target π)) s (D.store d') i)

structure Local : Prop where
  launch : D.Launch s π u hu q
  after : ∀ w, q.supports π u w → D.After s π forecast u hu q (q.finish π u w)

end FilterAccess

namespace Program
variable (F : Program T ι B H M) (A : Review T ι H) (s : Scale) (π : Input n ι)
    (D : FilterAccess ι H) (forecast : Node T ι H → ι → Prop)

def Filtered : Prop := ∀ t < T, ∀ u, A.invariant s π t u → ∀ hu : u.positive,
  D.Local s π forecast u hu (F u)

variable {F A s π D forecast}
    {a : World ι I B T} {i j : ℕ} {r u : Node T ι H}

theorem Valid.filter_at (V : F.Valid A s π) (C : F.Filtered A s π D forecast)
    (v : F.At π a i r) (hi : i < T) :
    D.Local s π forecast r v.positive (F r) :=
  C i hi r (v.invariant V.start.1 V.maintains) v.positive

theorem Adjacent.after (h : F.Adjacent π a i j r u) (V : F.Valid A s π)
    (C : F.Filtered A s π D forecast) :
    D.After s π forecast r h.first.positive (F r) u := by
  obtain ⟨w,hw,rfl,_⟩ := h.word
  exact (V.filter_at C h.first (h.later.trans_le h.last.time)).after w hw

theorem Adjacent.time (h : F.Adjacent π a i j r u) : j = i + (F r).plan.length := by
  obtain ⟨w,hw,_,ht⟩ := h.word
  rw [ht,hw.1]

end Program
end
end SFM.Prior.Control
