module

public import SFM.RepairTieWidth

/-!
# Observable tie charges on the common phase distribution
-/

@[expose] public section
namespace SFM.Repair.Tie

open Finset MeasuredSample Phases Phases.Scores Competitor LiveProgress Ties
open scoped Classical
noncomputable section

variable {α β γ ι Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq ι] [LinearOrder γ]
    {p : α → ℕ} {p' : ι → ℕ} {z : Z → α → ℝ} {z' : Z → ι → ℝ}
    {g : α → α} {o : α → Option ι} {T b n : ℕ} {θ δ : ℝ}
    (hc : (ordered (2^n) δ p z).Collapse (ordered (2^n) δ p' z') T o)
    (hb : 0 < b) (ht : b < T) (hδ : 0 < δ)
    (hg : ∀ a i, o a = some i → o (g a) = some i)

include hc hg
omit [Fintype β] [Fintype Z] [DecidableEq α] [DecidableEq ι] in
theorem member_mask (θ : ℝ) (k : Signs Z × Fin (2*2^n)) (a : α) (i : ι)
    (ha : o a = some i) :
    g a ∈ (ordered (2^n) δ p z).masks θ k ↔ i ∈ (ordered (2^n) δ p' z').masks θ k := by
  simp only [masks,PriceTransport.Mesh.mem_masks,hc.fields _ _ (hg a i ha)]
  rfl

include hb ht hδ

theorem actual_width (proj : Finset α → Finset β) (f : Table β)
    (θ : ℝ) (k : Signs Z × Fin (2*2^n)) :
    let s := ordered (2^n) δ p z
    let F := quotient s T o proj f
    cutWidth (table g (live s θ b) proj f) (s.masks θ k) =
      cutWidth (onRow p' δ b F)
        (PriceTransport.Mesh.allMasks (restricted (center δ p') z' (tick δ b)) n θ k) := by
  dsimp only
  rw [width_eq hc hb ht (member_mask hc hg θ k)]
  change cutWidth (part p' b _) _ = _
  rw [part_cut p' hδ, select_mask]

def inflation (α : Type) [Fintype α] := 2 * (Mesh.depth α : ℝ) * (4 * Mesh.logFactor α)

theorem actual_price (e : α ↪ γ) (hs : (ordered (2^n) δ p z).Balanced)
    (hl : 0 ≤ θ) (hu : θ ≤ 1) (proj : Finset α → Finset β)
    {f : Table β} (hf : IsSubmodular (f ∘ proj)) :
    let s := ordered (2^n) δ p z
    let F := quotient s T o proj f
    price e g (live s θ b) proj f ≤ inflation α *
      ∑ k, cutWidth (onRow p' δ b F)
        (PriceTransport.Mesh.allMasks (restricted (center δ p') z' (tick δ b)) n θ k) := by
  dsimp only
  refine (price_energy e hs hl hu (internal hc hb ht hg θ) hf).trans_eq ?_
  have he := sum_congr (show (univ : Finset (Signs Z × Fin (2*2^n))) = univ from rfl)
    fun k _ => actual_width hc hb ht hδ hg proj f θ k
  rw [← he, inflation]
  have hm (X Y Z : ℝ) : X * (4 * Y * Z) = X * (4 * Z) * Y := by ring
  exact hm _ _ _

end
end SFM.Repair.Tie
