module

public import SFM.InformationCostBoardSteady
public import SFM.FilterBoardPaid
public import SFM.FiniteMenuGlobal

/-!
# The feedback estimate for a concrete proposal table

No filter branch count is supplied. Only the local filter transitions,
ordinary drift check and the first quiet slate of prospective tests
are needed in addition to the ordinary birth count.
-/

@[expose] public section
namespace SFM.Prior.Control.Program
open Finset Budget Movement RestrictionAudit InformationCost
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}
    {I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J}
    {F : Program T ι B H M} {π : Input n ι} {s : Scale}
    {A : Review T ι H} {D : FilterAccess ι H} {forecast : Node T ι H → ι → Prop}

open FilterTail FiniteMenu

def Forecasts (F : Program T ι B H M) (A : Review T ι H) (s : Scale) (π : Input n ι)
    (K : Finset (Kernels.Form (SetAt n))) : Prop :=
  (source T ι H).quiet_at T enabled (fun u => (F u).first) (fun u => (F u).forecast)
    (fun i => (π.sample i).val) (bits (target π)) K s n (s.p (-960000)) (A.invariant s π)

theorem Valid.feedback {C : ℕ} {J₀ : Task T ι H} {K : Finset (Kernels.Form (SetAt n))}
    (V : F.Valid (J₀.review s π) s π)
    (bounds : Bounds s (Index n) n C (horizon (Index n) T))
    (hf : Local.family (Fin n) (Fin (slabSize s)) ⊆ K)
    (hF : F.Filtered (J₀.review s π) s π D (fun u => (F u).forecast))
    (hd : F.PassesDrift (J₀.review s π) s π D)
    (hq : F.Forecasts (J₀.review s π) s π K)
    (hc : F.epochs π ≤ s.p 1 * (s.p 32000024 + s.p 31360000 * F.omitted π)) :
    Feedback s (F.epochs π) (F.omitted π) :=
  V.ordered.feedback bounds hf (f := fun i => (π.sample i).val) (fun i => (π.sample i).property)
    (s.positive (-960000)) (J₀.guarded s π bounds.actual) (V.steady hF hd) hq
    (V.paid hF (J₀.separation s π)) hc

theorem family {s : Scale} (G : Global n) (hn : s.n = (n : ℝ)) :
    Local.family (Fin n) (Fin (slabSize s)) ⊆ G.target := by
  refine (G.family ?_).trans G.measured_in
  rw [Fintype.card_fin]
  apply Nat.ceil_le.mpr
  rw [← hn, ← s.unit]
  exact s.mono (by decide)

end
end SFM.Prior.Control.Program
