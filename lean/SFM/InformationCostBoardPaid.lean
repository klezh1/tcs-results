module

public import SFM.InformationCostKept
public import SFM.InformationCostFirstQuiet
public import SFM.FilterSlotAttempt

/-!
# What must be charged on an actual public trajectory

The step accounting identifies each physical erasure as a forecast
loss, a crossing, or a sweep overflow. At the birth and sweep nodes
all numerical checks involve only the finite prior.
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

open Budget FilterEpoch FilterSweep RelativeGain Resample

variable [Fintype R] {L : Type} [Fintype L]
    (P : Kernels.Problem Ω Code (SetAt n) A R Y S)
    (M : Macro ι (SetAt n) R Y B (Board T ι H) τ S)
    (π : Kernels.Law Ω ι) (leaving : Node T ι H → Prop)
    (X : L → ι → Bool) (s : Scale)
    (quiet sweeping : Node T ι H → Prop) (forecast : Node T ι H → ι → Prop)

def Paid : Prop :=
  let D := source T ι H
  let K := clock P M π leaving
  let z := blank T ι H
  ∀ (e : Tag T) (a : Point ι R B T) (r : Node T ι H)
    (v : liveAt P M π (K.entry T e) a r) (g : Ground n),
    r.data.stage = .setup g →
    ∀ W : Legal (D.timeline X n (K.entry T e) v.support e sweeping) T
        (fun w => (D.log P M π z).erase e w ≠ none),
    ∃ merges, Rules (s := s) W merges
      (D.initial_loss P M π z T enabled quiet forecast e)

def Guarded (I : ℕ → Node T ι H → Prop) (c : Bool → L) : Prop :=
  ∀ t < T, ∀ r, I t r → ∀ hr : r.positive, ∀ g, r.data.stage = .setup g →
    (∀ i, 0 < (r.rows hr).p i → ¬FilterBirth.atNode X c s n (source T ι H) r i) ∧
    (∀ q, 0 < born (r.rows hr) X q → 1 / (n : ℝ)^3 ≤ born (r.rows hr) X q)

/-- Check ordinary drift on a supported work visit of the same epoch.
No compatibility is assumed between separate paths which happen to
have equal total weights or the same public time. -/
def Steady : Prop :=
  let K := clock P M π leaving
  ∀ (e : Tag T) (a : Point ι R B T) (r : Node T ι H)
    (v : liveAt P M π (K.entry T e) a r) (g : Ground n), r.data.stage = .setup g →
    ∀ t < T, ∀ x, 0 < (startLaw (K.entry T e) v.support).p x →
      ∀ w, ∀ hw : liveAt P M π (instant P M π t) x w, tagAt w = e → sweeping w →
      ∀ q, 9 / 10 * born (r.rows v.positive) X q ≤ born (w.rows hw.positive) X q

omit [Fintype L] in
theorem Steady.legal {P : Kernels.Problem Ω Code (SetAt n) A R Y S}
    {M : Macro ι (SetAt n) R Y B (Board T ι H) τ S}
    {π : Kernels.Law Ω ι} {leaving sweeping : Node T ι H → Prop} {X : L → ι → Bool}
    (h : Steady P M π leaving X sweeping) {e : Tag T} {a : Point ι R B T}
    {r : Node T ι H} {g : Ground n}
    (v : liveAt P M π ((clock P M π leaving).entry T e) a r)
    (hs : r.data.stage = .setup g)
    (hf : ∀ q, 0 < born (r.rows v.positive) X q →
      1 / (n : ℝ)^3 ≤ born (r.rows v.positive) X q) :
    let D := source T ι H
    let u := (clock P M π leaving).entry T e
    FilterSweep.Legal (D.timeline X n u v.support e sweeping) T
      (fun w => (D.log P M π (blank T ι H)).erase e w ≠ none) := by
  let D := source T ι H
  let u := (clock P M π leaving).entry T e
  refine InformationCost.legal u v.support _ n _ _ _ _ ?_ ?_
  · intro q
    rw [v.ordinary]
    exact hf q
  · intro t ht x hx htime haw q
    obtain ⟨w,hw,he,hz⟩ := D.wake X n u v.support e sweeping ht hx ⟨htime,haw⟩
    have hh := h e a r v g hs t ht x hx w hw he hz q
    rw [v.ordinary]
    refine hh.trans_eq ?_
    rw [← hw.ordinary]
    unfold born
    simp only [startLaw, Stop.row, launch]


end
end SFM.Prior.Control
