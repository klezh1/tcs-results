module

public import SFM.BaseFieldObserved
public import SFM.RelativeGainObserved
public import SFM.FiniteMenuLedgerObserved

/-!
# Progress at a live station with paid comparisons

Choose sparse tickets before testing the normalization. Their actual billed
mass determines the common scale. The same archive is readable at this scale
because adjusting the bill changes neither the posterior nor the paid history.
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

set_option maxHeartbeats 1800000 in
theorem from_archive (B : Type) [Fintype B] (hM : M.Ready)
    (hfloor : FiniteMenu.Listed M.numbers (Sparse.SceneScale.floor s)⁻¹)
    (hl : ∀ i : ℤ, -2^64 ≤ i → i ≤ 2^64 → FiniteMenu.Listed M.numbers (s.p i))
    (hf : (front T G C π h).paid u b E R.nextFile)
    (hp : (pricePart T G C M π h).paid u b E R.nextFile)
    (J : Archive G π M h) (hj : (J.part T C).paid u b E R.nextFile) :
    Station.decision M B π u hu E := by
  apply R.decide_after h B hM hl hf hp
  intro A
  obtain ⟨a,L,_,cells⟩ := A.paid_choices J hj
  have hi : A.Tickets := ⟨a,L,cells⟩
  obtain ⟨Q,hw⟩ := A.choose_tickets hM.sized hf hi
  refine ⟨Q,?_⟩
  let Z := A.adjust hM.sized hf Q
  intro hv
  obtain ⟨_,W,selected,_⟩ := Z.paid_choices J hj
  exact ⟨Z.primary B hv hM hf hfloor W selected,
    Z.strips_at B hv hM.sized hf hfloor (Z.outside B hv hM hf) hw⟩

end
end SFM.Prior.Control.Station
