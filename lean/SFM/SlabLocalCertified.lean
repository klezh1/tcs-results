module

public import SFM.SlabLocalRoute
public import SFM.InformationCostProbeCurrent
public import SFM.RelativeGainState

/-!
# Persistent birth records in a work file

Updating the ledger or the graph does not change the birth geometry.
A width form remains readable as the paid history grows. Its calibration
and the sampled tail estimate survive restriction to positive rows.
-/

@[expose] public section
namespace SFM.SlabLocal.Stored.Known
open Finset Slab Kernels
open scoped Classical

variable {n : ℕ} {α ι σ : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] {ρ : RestrictionAudit.Labels (Fin n) α}
  {D : Layout α ι σ} {M : FiniteMenu.Global n} {R : Stored n σ}
  {l k : List (Finset (Fin n))}

omit [Fintype σ] in
theorem extend (h : R.Known M ρ D l) (hk : l ⊆ k) : R.Known M ρ D k :=
  ⟨hk h.empty,hk h.full,hk h.sampled,h.measured,
    fun z => FiniteMenu.support_mono (h.paid z) (fun _ hq => hk hq),
    fun z => ⟨hk (h.endpoints z).1,hk (h.endpoints z).2⟩⟩

end SFM.SlabLocal.Stored.Known

namespace SFM.Prior.Control
open Finset Budget RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T b : ℕ} {ι : Type} [Fintype ι] {s : Scale} {G : Grid s n}
    {C : Ground n → Type} {g : Ground n}
    {π : Input n ι} {u v : Desk T G ι C} {M : FiniteMenu.Global n}

namespace File

def stored (f : File s G ι C g) (π : Input n ι) (b : ℕ)
    (ho : f.registers.frozen.Open (target π)) :=
  f.widths.read (f.registers.frozen.epoch (target π) b ho).initial.Survivor (FiniteMenu.entry ∅)

structure Certified (f : File s G ι C g) (M : FiniteMenu.Global n) (π : Input n ι)
    (b : ℕ) (u : Desk T G ι C) : Prop where
  opened : f.registers.frozen.Open (target π)
  paid : (f.stored π b opened).Known M g.labels (Probe.standard (f := f) (π := π) b opened).birth.layout
    u.paid
  good : ∀ i, 0 < u.weight i →
    (f.stored π b opened).Good g.labels (Probe.standard (f := f) (π := π) b opened).birth.layout s
      ((Probe.standard (f := f) (π := π) b opened).size g) (Probe.table π i)

namespace Certified
variable {f f' : File s G ι C g} (h : f.Certified M π b u)

include h in
theorem transfer (hp : f'.prior = f.prior) (hw : f'.widths = f.widths)
    (hl : u.paid ⊆ v.paid) (hs : ∀ i, 0 < v.weight i → 0 < u.weight i) :
    f'.Certified M π b v := by
  rcases f with ⟨⟨⟨μ,_,_,_⟩,_,_⟩,_,_,z,_⟩
  rcases f' with ⟨⟨⟨μ',_,_,_⟩,_,_⟩,_,_,z',_⟩
  change μ' = μ at hp
  change z' = z at hw
  subst μ' z'
  exact ⟨⟨h.opened.hn,h.opened.scale,h.opened.poly,h.opened.separated⟩,
    h.paid.extend hl,fun i hi => h.good i (hs i hi)⟩

include h in
theorem after {I J B : Type} [Fintype B] {K : Kernels.Menu (SetAt n) I J}
    (q : Proposal T ι B (File s G ι C) K) (l : Tape I B)
    (hp : f'.prior = f.prior) (hw : f'.widths = f.widths) :
    f'.Certified M π b (q.finish π u l) :=
  h.transfer hp hw (q.paid_subset π u l) (q.prior_row π u l)

end Certified
end File

namespace Installation
variable {t : ℕ} {D : Task T ι (File s G ι C)} (J : Installation D s π t u g)
    (hu : u.positive) (M : FiniteMenu.Global n) (B : Type) [Fintype B]

theorem file_certified (l : Tape M.I B) (R : J.Data G hu) (r : Reply M.I)
    (h : J.Receipt G hu M (J.save hu M B) l ((J.desk hu M B).finish π u l) R r) :
    (File.start G C g (u.rows hu) R).Certified M π t ((J.desk hu M B).finish π u l) := by
  refine ⟨J.checked G hu,?_,?_⟩
  · change ((Widths.save R).read (J.epoch G hu).initial.Survivor (FiniteMenu.entry ∅)).Known
      M g.labels (J.layout G hu) ((J.desk hu M B).finish π u l).paid
    rw [Widths.read_save R]
    exact h.paid
  · intro i hi
    change ((Widths.save R).read (J.epoch G hu).initial.Survivor (FiniteMenu.entry ∅)).Good
      g.labels (J.layout G hu) s (J.sizes G hu) (π.sample i).val
    rw [Widths.read_save R]
    exact h.certified i hi

end Installation
end
end SFM.Prior.Control
