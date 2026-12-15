module

public import SFM.InternalPriceAbsolute
public import SFM.RestrictionAuditSlab

/-!
# The actual within-slab reference policy

After the outer coin has selected one slab, compute its local sign
bases at the original addresses, read their absolute values, and draw
one coordinate. No sign basis of any unselected slab is requested.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels Transfer FiniteMenu FiniteMenu.Simulation MeasuredSample
  Slab RestrictionAudit
open scoped Classical
noncomputable section

variable {α β γ ι σ : Type}
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype ι] [DecidableEq ι] [LinearOrder γ]
  (ρ : Labels α β) (r : β ↪ γ) (D : Layout β ι σ) (s : σ)
  {F G : Finset (Form (Finset α))}

theorem localPolicy (hf : G ⊆ F) (hl : absoluteMenu G β ⊆ F)
    (hg : ∀ i ∈ D.atoms s, Local.family α ↥(D.A i) ⊆ G)
    (hz : FiniteMenu.const 0 ∈ G) (B : Form (Finset α)) (hb : B ∈ F) :
    ∃ t : ∀ h : List (Finset α), Tree (menu F) (Option β) h
      (0 + 1 + 36 * (D.region s).card ^ 4) (Fintype.card β + 1),
      ∀ (h : List (Finset α)) (x : Finset α → ℝ) (v : Visit D r),
        IsSubmodular x → v.f = RestrictionAudit.table ρ x →
        B.Supported h → B.eval x = 2 * v.allowance s → ∀ g : Option β → ℝ,
        payoff (menu F) x g (t h) = ∑ i, (coordWeights v s).prob i * g i := by
  obtain ⟨p, hp⟩ := slab_prices ρ r D s hg hz
  refine ⟨fun _ => readCoordinate hf hl B hb ∅ p, ?_⟩
  intro h x v hx hx' hs he g
  have hlift := D.region_lift v.lift s
  rw [hx'] at hlift
  obtain ⟨hs', hprice⟩ := hp x h hx
  apply readCoordinate_payoff hf hl B hb ∅ p x _ hs hs'
  let y := (SignOracle.finish (observe G) x h p).2
  have heq (i : β) : |(y i).val.eval x| = if i ∈ D.region s then |v.b i| else 0 := by
    rw [show (y i).val.eval x = _ from hprice v.b hlift i, apply_ite abs, abs_zero]
  have hnorm : ∑ i, |(y i).val.eval x| = Slab.norm v.b (D.region s) := by
    simp only [heq, sum_ite_mem, univ_inter, Slab.norm]
  change ∀ i, (coordWeights v s).mass i =
      if B.eval x < ∑ j, |(y j).val.eval x| then 0 else |(y i).val.eval x| / B.eval x
  intro i
  rw [hnorm, heq, he]
  by_cases hi : i ∈ D.region s <;> simp [coordWeights, Visit.coordProb, hi]

end
end SFM.InternalPrice
