module

public import SFM.SlabLocalReceipts

/-!
# The actual station's slab menu

A station has already recorded the time bound and the physical width
samples. Once the primary and sparse integrals and the price amount
are paid, every positive measured frame supports the slab tests.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset RestrictionAudit LiveProgress LiveProgress.Reset
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T b t : ℕ} {ι β : Type} [Fintype ι] [LinearOrder β] {s : Budget.Scale}
    {G : Grid s n} {C : Ground n → Type} {g : Ground n}
    {π : Input n ι} {u : Desk T G ι C} {M : FiniteMenu.Global n}
    {E : Epoch g ι} {f : File s G ι C g} {hu : u.positive} {hn : 2 ≤ n}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    {L : Inventory T G ι C} (R : Station L M π hn t u hu b E f K)
    (reply : LiveProgress.Reply R.center.law (fun i => (π.sample i).val) M.target u.paid)
    (hc : R.center.Thresholds) {r : Fin E.live.size ↪ β}
    {k : R.center.birth.SlotIndex}
    (V : (R.center.reached R.work.checked reply hc).site.Measurements r
      (Design.scale R.center.projection.active k))

theorem slab_prices
    (hw : FiniteMenu.Listed M.numbers (s.p (-31999680)))
    (hg : FiniteMenu.Listed M.numbers (s.p (-32000704)))
    (hk : FiniteMenu.Listed M.numbers (s.p (-1025)))
    (hB : LiveProgress.Reply.Paid (ν := R.center.law) (f := fun i => (π.sample i).val)
      (l := u.paid) M.sums V.B)
    (hm : LiveProgress.Reply.Paid (ν := R.center.law) (f := fun i => (π.sample i).val)
      (l := u.paid) M.sums V.M) :
    V.frame.PaidTerms M (fun i => (π.sample i).val) u.paid :=
  R.center.paid_terms R.work.checked reply hc V hw hg hk hB hm

theorem slab_test (B : Type) [Fintype B]
    (paid : V.frame.PaidTerms M (fun i => (π.sample i).val) u.paid)
    (hp : V.frame.Positive) :
    V.frame.SlabTest s (testsAt M π.sample B s u hu) :=
  R.center.slab_test R.work.checked reply hc V B R.time.le R.valid.1.1
    R.work.remembered rfl paid hp

section Padded
variable {D : FiniteMenu.Padding.Size n} {g : Ground D.m}
    {G : Grid D.scale D.m} {C : Ground D.m → Type} {π : Input D.m ι}
    {u : Desk T G ι C} {M : FiniteMenu.Global D.m}
    {E : Epoch g ι} {f : File D.scale G ι C g} {hu : u.positive} {hn : 2 ≤ D.m}
    {K : FilterSweep.Control.Tick (target π) D.scale f.prior (u.rows hu) E f.store}
    {L : Inventory T G ι C} (R : Station L M π hn t u hu b E f K)
    (reply : LiveProgress.Reply R.center.law (fun i => (π.sample i).val) M.target u.paid)
    (hc : R.center.Thresholds) {r : Fin E.live.size ↪ β}
    {k : R.center.birth.SlotIndex}
    (V : (R.center.reached R.work.checked reply hc).site.Measurements r
      (Design.scale R.center.projection.active k))

theorem paid_terms (hM : M.Sized)
    (hB : LiveProgress.Reply.Paid (ν := R.center.law) (f := fun i => (π.sample i).val)
      (l := u.paid) M.sums V.B)
    (hm : LiveProgress.Reply.Paid (ν := R.center.law) (f := fun i => (π.sample i).val)
      (l := u.paid) M.sums V.M) :
    V.frame.PaidTerms M (fun i => (π.sample i).val) u.paid :=
  R.center.priced R.work.checked reply hc V hM rfl rfl rfl hB hm

end Padded
end
end SFM.Prior.Control.Station
