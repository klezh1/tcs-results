module
public import SFM.RelativeGainCellCompile
public import SFM.FiniteMenuProject

/-!
# Projecting a measured finite-valued policy to the paid table

All physical histories supporting the virtual addresses and offset use
the same finite list of projected forms. A common current sign vector
is needed only on the relevant rows. No behavior at a null or rejected
row is used for the payoff identity.
-/

@[expose] public section
namespace SFM.RelativeGain.Physical
open Finset MeasuredSample FiniteMenu PolicyTrace
open scoped Classical
noncomputable section

variable {α Q Y I : Type} [Fintype α] [DecidableEq α] [Fintype Q]
    {h : History α} {v : Goal α Y} {F : Forms α} {q b : ℕ}
    {G : Finset (Kernels.Form Q)} {paid : List Q}
    {φ : Finset α → Q} {o : Option Q}
    (e : Projected (menu F) φ o G)
    (hk : ∀ a ∈ h, φ a ∈ paid) (ho : (offset o).Supported paid)
    (legal : (Q → ℝ) → Prop) (x : I → {f // legal f}) (kept : I → Prop)
    (r : Kernels.Menu.Signs ↥G)
    (hr : ∀ i, kept i → observe G (x i).val paid = r)
    (hs : ∀ i, kept i → IsSubmodular (localTable φ o (x i).val))

include e hk ho hr hs in
theorem discrete_project (hv : Implements h q b (discrete α Y) v F) :
    ∃ p : Tree (menu G) Y paid q b, ∀ i, kept i → ∀ g : Y → ℝ,
      (trial (MeasuredSample.experiment (menu G) legal (fun _ _ => True)) (x i) p).mean
        (fun z => g z.answer) = v (localTable φ o (x i).val) g := by
  obtain ⟨p, _, hp⟩ := hv F (Subset.refl F) h (List.Subset.refl h)
  change Kernels.Menu.Signs ↥F → Tree (menu F) Y h q b at p
  refine ⟨e.policy hk ho (p (e.decode h r)), fun i hi g => ?_⟩
  rw [trial_payoff, e.policy_payoff, ← hr i hi, e.decode_eq hk ho]
  exact hp _ (hs i hi) g

end
end SFM.RelativeGain.Physical
