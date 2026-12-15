module

public import SFM.InternalPriceSlab

/-!
# Signed reports for the reference sampler

The observable bit is obtained from a supported affine form after the
local basis has been read. No additional oracle calls or ratio tests
are needed to distinguish the two signed prices of a sampled coordinate.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels Transfer FiniteMenu FiniteMenu.Simulation MeasuredSample
  Slab RestrictionAudit
open scoped Classical
noncomputable section

variable {Q α β γ ι σ : Type} [Fintype β]

def mark (v : β → Bool) : Option β → Option β × Bool
  | none => (none, false)
  | some i => (some i, v i)

def marked {F G : Finset (Form Q)} (hf : G ⊆ F) (hl : absoluteMenu G β ⊆ F)
    (B : Form Q) (hb : B ∈ F) (l : List Q) (v : Menu.Signs ↥F) (y : β → ↥G) :
    Tree (menu F) (Option β × Bool) l 0 (Fintype.card β + 1) :=
  report (mark fun i => (v ⟨_, hf (y i).property⟩).1) (oneCoordinate hf hl B hb l v y)

variable [Fintype α] [DecidableEq α] [DecidableEq β] [Fintype ι] [DecidableEq ι]
  [LinearOrder γ] (ρ : Labels α β) (r : β ↪ γ) (D : Layout β ι σ) (s : σ)
  {F G : Finset (Form (Finset α))}

theorem marked_policy (hf : G ⊆ F) (hl : absoluteMenu G β ⊆ F)
    (hg : ∀ i ∈ D.atoms s, Local.family α ↥(D.A i) ⊆ G)
    (hz : FiniteMenu.const 0 ∈ G) (B : Form (Finset α)) (hb : B ∈ F) :
    ∃ t : ∀ h : List (Finset α), Tree (menu F) (Option β × Bool) h
      (0 + 1 + 36 * (D.region s).card ^ 4) (Fintype.card β + 1),
      ∀ (h : List (Finset α)) (x : Finset α → ℝ) (v : Visit D r),
        IsSubmodular x → v.f = RestrictionAudit.table ρ x →
        B.Supported h → B.eval x = 2 * v.allowance s → ∀ g : Option β × Bool → ℝ,
        payoff (menu F) x g (t h) =
          ∑ i, (coordWeights v s).prob i * g (mark (fun j => decide (0 ≤ v.b j)) i) := by
  obtain ⟨p, hp⟩ := slab_prices ρ r D s hg hz
  refine ⟨fun _ => after hf ∅ (marked hf hl B hb) p, ?_⟩
  intro h x v hx hx' hs he g
  have hlift := D.region_lift v.lift s
  rw [hx'] at hlift
  obtain ⟨hs', hprice⟩ := hp x h hx
  let z := SignOracle.finish (observe G) x h p
  let y := z.2
  have heq (i : β) : |(y i).val.eval x| = if i ∈ D.region s then |v.b i| else 0 := by
    rw [show (y i).val.eval x = _ from hprice v.b hlift i, apply_ite abs, abs_zero]
  have hnorm : ∑ i, |(y i).val.eval x| = Slab.norm v.b (D.region s) := by
    simp only [heq, sum_ite_mem, univ_inter, Slab.norm]
  have hw : ∀ i, (coordWeights v s).mass i =
      if B.eval x < ∑ j, |(y j).val.eval x| then 0 else |(y i).val.eval x| / B.eval x := by
    intro i
    rw [hnorm, heq, he]
    by_cases hi : i ∈ D.region s <;> simp [coordWeights, Visit.coordProb, hi]
  have ht : B.Supported (∅ :: z.1) :=
    support_mono hs fun _ hi => List.mem_cons_of_mem _ (finish_contains (observe G) x h p _ hi)
  have hy (i : β) : (y i).val.Supported (∅ :: z.1) :=
    support_mono (hs' i) fun _ hi => List.mem_cons_of_mem _ hi
  rw [payoff_after]
  dsimp only
  rw [marked, payoff_report, oneCoordinate_payoff hf hl B hb x y ht hy _ hw]
  refine sum_congr rfl fun i _ => ?_
  cases i with
  | none => rfl
  | some i =>
    by_cases hi : i ∈ D.region s
    · have hv : (y i).val.eval x = v.b i := (hprice v.b hlift i).trans (ite_eq_left hi)
      simp only [Function.comp_apply, mark]
      rw [observe_form (hf (y i).property) (hy i) x, hv]
    · simp [Weights.prob, coordWeights, hi]

end
end SFM.InternalPrice
