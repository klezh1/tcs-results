module

public import SFM.SlabLocalStation
public import SFM.LiveProgressSize

/-!
# The sampled tail fits the live slab allowance

The measured total replaces only the provisional primary contribution.
It leaves this bound on the number of low slabs unchanged.
-/

@[expose] public section
namespace SFM.InformationCost.Large
open FilterTail

theorem live_tail {s : Budget.Scale} {n : ℕ} (h : Large s n) :
    (tailCap s : ℝ) ≤ s.p 160001 := by
  have hx : logTail s + 1 ≤ s.p 1 := by
    have hn : 0 ≤ logTail s := sq_nonneg _
    linarith only [log_slack h.bounds,hn]
  exact (tail_upper s).trans ((mul_le_mul_of_nonneg_left hx (s.nn 160000)).trans_eq
    (s.mul 160000 1))

end SFM.InformationCost.Large

namespace SFM.Prior.Control.Center
open Finset RestrictionAudit Slab SlabSlack LiveProgress Interleave
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι β : Type} [Fintype ι] [LinearOrder β] {g : Ground n} {s : Budget.Scale}
    {G : Grid s n} {C : Ground n → Type} {π : Input n ι} {u : Desk T G ι C}
    {hu : u.positive} {b : ℕ} {E : Epoch g ι} {f : File s G ι C g}
    (P : Center π u hu b E f) {M : FiniteMenu.Global n}
    (h : f.Certified M π b u)
    (reply : LiveProgress.Reply P.law (fun i => (π.sample i).val) M.target u.paid)
    (hc : P.Thresholds) (r : Fin E.live.size ↪ β) (t : Scale P.projection.active.Index)

theorem measurements_N (hs : f.Screened π b E) (hp : ¬f.pending)
    (B D : ι → ℝ) (hn : ∀ i ∈ P.law.support, 0 ≤ B i)
    (hd : ∀ i ∈ P.law.support,
      Transport.W t.cost (balanced ((P.reached h reply hc).site.visit r i).g) ≤ D i)
    (hl : InformationCost.Large s n) :
    ((P.measurements h reply hc r t hs hp B D hn hd).frame.N : ℝ) ≤ s.p 160001 :=
  hl.live_tail

end
end SFM.Prior.Control.Center
