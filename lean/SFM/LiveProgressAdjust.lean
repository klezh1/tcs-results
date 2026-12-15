module

public import SFM.LiveProgressCollector

/-!
# Choosing sparse tickets after the stored words are known

The price measurement concerns the stored lookup and the physical
table. It is independent of which sparse tickets were chosen. We can
therefore replace the initial tickets by those whose comparison probes
are installed, recompute the exchange term, and only then inspect the
sign of the resulting scale.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset RestrictionAudit InformationCost LiveProgress LiveProgress.Reset
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (Projection mesh)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale} {G : Grid s n}
    {C : Ground n → Type} {g : Ground n} {b t : ℕ}
    {M : FiniteMenu.Global n} {π : Input n ι} {u : Desk T G ι C}
    {hu : u.positive} {hn : 2 ≤ n} {E : Epoch g ι} {f : File s G ι C g}
    {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    (R : Station L M π hn t u hu b E f K) (h : Large s n)

local notation "P₀" => R.center.projection.active
local notation "D₀" => R.design h
local notation "Y₀" => R.picture.strips h
local notation "t₀" => Design.scale P₀ R.center.birth.slot
local notation "w₀" => Design.both D₀ P₀

namespace Observed
variable {R h} (A : R.Observed h)

def adjust (hM : M.Sized) (hf : (front T G C π h).paid u b E R.nextFile)
    (Q : Strips.Decisions A.V.frame Y₀) : R.Observed h :=
  let U := (D₀).measure P₀ Y₀ A.V Q
  let hm := (D₀).measured P₀ Y₀ A.V Q
  let paid := R.integral_paid h R.readout A.cuts U Q hM hf hm
  { cuts := A.cuts
    V := U
    Q := Q
    sum := hm
    paid := ⟨A.paid.count,A.paid.w,A.paid.g,A.paid.k,paid,A.paid.M,A.paid.L,A.paid.E⟩
    pilot := ⟨A.pilot.estimate⟩
    tail := A.tail
    source := { d := A.source.d
                q := A.source.q
                b := A.source.b
                timed := A.source.timed
                calls := A.source.calls
                bits := A.source.bits
                stock := A.source.stock
                bound := A.source.bound
                bias := A.source.bias } }

abbrev Presented (B : Type) [Fintype B] : Prop :=
  ∀ hp : A.V.frame.Positive,
    Nonempty (A.Primary B hp) ∧ Nonempty (A.StripsAt B hp h.split_rate.choose)

theorem solve (B : Type) [Fintype B] (hM : M.Ready)
    (hf : (front T G C π h).paid u b E R.nextFile) (hw : A.Presented B) :
    Station.decision M B π u hu E := by
  apply A.decide B
  intro hv slabs
  obtain ⟨⟨primary⟩,⟨strips⟩⟩ := hw hv
  exact A.data B hv hM.sized hf (A.outside B hv hM hf) slabs primary
    (h.split_rate.choose_spec.2.2 _ _ R.center.birth.card (D₀).tick)
    h.split_rate.choose_spec.2.1 strips

end Observed

theorem decide_after (B : Type) [Fintype B] (hM : M.Ready)
    (hl : ∀ i : ℤ, -2^64 ≤ i → i ≤ 2^64 → FiniteMenu.Listed M.numbers (s.p i))
    (hf : (front T G C π h).paid u b E R.nextFile)
    (hp : (pricePart T G C M π h).paid u b E R.nextFile)
    (installed : ∀ A : R.Observed h, ∃ Q : Strips.Decisions A.V.frame Y₀,
      (A.adjust hM.sized hf Q).Presented B) :
    Station.decision M B π u hu E := by
  obtain ⟨A⟩ := R.observe_price h hM.sized (hl _ (by decide) (by decide))
    (hl _ (by decide) (by decide)) (hl _ (by decide) (by decide)) hf hp
  obtain ⟨Q,hQ⟩ := installed A
  exact (A.adjust hM.sized hf Q).solve B hM hf hQ

end
end SFM.Prior.Control.Station
