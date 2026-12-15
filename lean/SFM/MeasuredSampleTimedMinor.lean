module

public import SFM.MeasuredSampleTimed

/-!
# Quantitative compilation in local coordinates
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset Kernels FiniteMenu FiniteMenu.Simulation
open scoped Classical
noncomputable section

variable {α β γ : Type} [Fintype α] [Fintype β]
    {φ : Finset β → Finset α} {o : Option (Finset α)}
    {h : History α} {l : History β}

variable [DecidableEq α] [DecidableEq β] {q b : ℕ} {D : Decoder β γ} {v : Goal β γ}

theorem Timed.within (hv : Timed l q b D v) (hp : Mapped φ o h l)
    (hf : ∀ f, IsSubmodular f → IsSubmodular (localTable φ o f)) :
    Timed h q b (MeasuredSample.within φ o D) (fun f => v (localTable φ o f)) := by
  obtain ⟨F,hF⟩ := hv
  obtain ⟨p,hs,hl⟩ := hF F (Subset.refl _) l (List.Subset.refl _)
  refine ⟨projections (Finset α) (FiniteMenu.forms (menu F)), fun G hG t ht => ?_⟩
  let e := Projected.of_subset (menu F) φ o hG
  have hpt := hp.mono ht
  refine ⟨fun r => e.policy hpt.1 hpt.2 (p (e.decode l r)), fun r => ?_, fun f hsub g => ?_⟩
  · exact e.safe hpt.1 hpt.2 _ (hs _) (fun k _ hk ho _ hc => ⟨k, ⟨hk,ho⟩,hc⟩)
  · have hd : e.decode l (observe G f t) = observe F (localTable φ o f) l :=
      e.decode_eq hpt.1 hpt.2 _
    refine (e.policy_payoff f (fun c => g (D.eval (localTable φ o f) c)) hpt.1 hpt.2
      (p (e.decode l (observe G f t)))).trans ?_
    rw [hd]
    exact hl _ (hf _ hsub) _

theorem Timed.project_discrete {v : Goal β γ} (hv : Timed l q b (discrete β γ) v)
    (hp : Mapped φ o h l) (hf : ∀ f, IsSubmodular f → IsSubmodular (localTable φ o f)) :
    Timed h q b (discrete α γ) (fun f => v (localTable φ o f)) :=
  (hv.within hp hf).post (d := 0) (e := 0) (k := fun z _ g => g z)
    (fun t _ z _ => fixed t 0 0 z)

end
end SFM.MeasuredSample

