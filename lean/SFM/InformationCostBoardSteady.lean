module

public import SFM.InformationCostBoardGuard
public import SFM.FilterSliceTrace

/-!
# Deriving sweep stability from the ordinary test

The stored setup law is identified by the physical-register induction.
The controller only compares the representatives of its current ground,
and needs no assertion about distinct histories with equal weight.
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

def Drift (s : Scale) (π : Input n ι) (D : FilterAccess ι H)
    (u : Node T ι H) (hu : u.positive) {g : Ground n} (d : H g) : Prop :=
  ∀ i j, i ≠ j →
    |distance (u.rows hu) (target π) (g.origin i) (g.origin j) -
      distance (D.prior d) (target π) (g.origin i) (g.origin j)| ≤
    s.p (-4) * distance (D.prior d) (target π) (g.origin i) (g.origin j)

def PassesDrift (F : Program T ι B H M) (A : Review T ι H)
    (s : Scale) (π : Input n ι) (D : FilterAccess ι H) : Prop :=
  ∀ t < T, ∀ u, A.invariant s π t u → ∀ hu : u.positive, (F u).sweeping →
    ∀ g b E d, u.data.stage = .work g b E d → Drift s π D u hu d

theorem Valid.steady (V : F.Valid A s π) (C : F.Filtered A s π D forecast)
    (hs : F.PassesDrift A s π D) :
    Steady (P M) (F.run π) π (fun u => (F u).leaving)
      (bits (target π)) (fun u => (F u).sweeping) := by
  intro e a r v g hr t ht x hx u hu he hw
  let S : F.Slice π e := ⟨a,r,g,v,hr⟩
  obtain ⟨g',b,E,d,hwork⟩ := (V.filter_at C hu ht).launch.work (.inl hw)
  have hprior : D.prior d = r.rows v.positive := (S.scan V C hx hu he hwork).prior
  have hg : g' = g := (S.same_work V hx hu he hwork).2
  have hi := hu.invariant V.start.1 V.maintains
  have htest := hs t ht u hi hu.positive hw g' b E d hwork
  unfold Drift at htest
  rw [hprior] at htest
  have h₁ := (v.invariant V.start.1 V.maintains).1.2.1.retained g' (.inr (hg.symm ▸ hr))
  have h₂ := (hi.1.2.1.work _ _ _ _ hwork).2.1
  have hvalid : g'.Valid (fun i => max (r.weight i) (u.weight i)) (target π) := by
    intro i hi'
    exact (lt_max_iff.mp hi').elim (h₁ i) (h₂ i)
  exact FilterSweep.Control.ordinary_regular s hvalid
    (fun i h => ((r.support v.positive i).mp h).trans_le (le_max_left _ _))
    (fun i h => ((u.support hu.positive i).mp h).trans_le (le_max_right _ _)) htest

end
end SFM.Prior.Control.Program

