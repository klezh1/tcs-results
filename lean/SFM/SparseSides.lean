module
public import SFM.SparseClearance
public import SFM.BaseFieldMode
import Mathlib.Tactic.Positivity

/-!
# The moving and fixed lists in a sparse experiment

The geometry is on the original set of labels, including fixed labels.
Both mask lists are on the quotient. A group cannot have more moving
tiles than the number of original supported labels, since its anchors
come from the actual tiles and are distinct.
-/

@[expose] public section
namespace SFM.Sparse
open Finset Layers Budget PressureAssembly RestrictionAudit PermutationClock
noncomputable section

variable {χ α ι W γ δ : Type*} {E : Finset χ} {he : E.Nonempty}
  {l : χ → χ → ℝ} {x : χ → ℝ} {n k : ℕ} {a ε ζ r C : ℝ}
  {s : Scale} {lift : ι ↪ χ} {q : ι → ℝ} {raw dist : ι → ι → ℝ}

/-- The conditional disagreement distance is comparable to the
frozen distance on live representatives. -/
structure Chart (lift : ι ↪ χ) (q : ι → ℝ) (raw dist : ι → ι → ℝ)
    (l : χ → χ → ℝ) (r C : ℝ) : Prop where
  pseudo : IsPseudometric l
  direct : ∀ i j, l (lift i) (lift j) = r * raw i j + |q i-q j| / 16
  upper : ∀ i j, raw i j ≤ C * dist i j
  lower : ∀ i j, dist i j ≤ C * raw i j

variable [Fintype W] {L : Side α ι W γ} {R : Side α ι W δ}
  {rep : ι → α} {d : α → α → ℝ}

/-- The identity orders certify membership of each tile's atoms in
one of the actual moving lists. -/
theorem identity_order {i : γ} {j : Fin (L.size i + 1)}
    {u : ι} (hu : u ∈ L.tilesOf i j) :
    u ∈ L.atoms (fun _ => Equiv.refl _) (L.window i) := by
  refine List.mem_flatten.mpr ⟨_, ?_, hu⟩
  unfold Side.order schedule
  refine List.mem_flatMap.mpr ⟨i,
    ((L.grouped.2 (L.window i) (mem_univ _)).2 i).mpr rfl, ?_⟩
  exact List.mem_ofFn.mpr ⟨j, rfl⟩

variable [Fintype ι] [DecidableEq ι] {φ : ι → ℝ} {u t : W → ℝ}

structure Masks (L : Side α ι W γ) (R : Side α ι W δ) (rep : ι → α)
    (q φ : ι → ℝ) (u t : W → ℝ) : Prop where
  anchors : Anchored L rep
  strips : ∀ w, Strip q φ (u w) (t w)
  left : ∀ w z, ∀ i ∈ L.atoms z w, i ∈ Strip.left q φ (u w) (t w)
  right : ∀ w z, ∀ i ∈ R.atoms z w, i ∈ Strip.right q φ (u w) (t w)

namespace Masks

variable (h : Masks L R rep q (phase ε ζ n x k ∘ lift) u t)
  (g : Fold E he l a ε ζ n x) (ha : a ≤ 1) (hk : k < n)
  (c : Clearance s (period ζ n k) C ε r)

include h in
theorem negative {w : W} {z : L.Draw} {i : ι} (hi : i ∈ L.atoms z w) :
    phase ε ζ n x k (lift i) < 0 :=
  (h.strips w).negative (h.left w z i hi)

include h in
theorem tile_negative {i : γ} {j : Fin (L.size i + 1)}
    {v : ι} (hv : v ∈ L.tilesOf i j) : phase ε ζ n x k (lift v) < 0 :=
  h.negative (identity_order hv)

include h g ha hk

theorem inside (hl : IsPseudometric l) {w : W} {z : L.Draw} {i : ι}
    (hi : i ∈ L.atoms z w) : lift i ∉ E :=
  (g.inside hl ha hk (h.negative hi)).1

theorem sizes [Fintype χ] [DecidableEq χ] (hl : IsPseudometric l)
    (hs : r ^ 2 * (Eᶜ.card : ℝ) ≤ s.p (-16)) (i : γ) :
    r ^ 2 * ((L.size i + 1 : ℕ) : ℝ) ≤ s.p (-16) := by
  choose y hy heq using h.anchors i
  have hin (j : Fin (L.size i + 1)) : lift (y j) ∈ Eᶜ :=
    mem_compl.mpr (h.inside g ha hk hl (identity_order (hy j)))
  have hcard := Fintype.card_le_of_injective
    (fun j => (⟨lift (y j), hin j⟩ : ↥(Eᶜ)))
    (fun j j' hh => L.injective i (show L.anchor (L.tilesOf i j) = L.anchor (L.tilesOf i j')
      by rw [heq j, heq j', lift.injective (congrArg Subtype.val hh)]))
  rw [Fintype.card_fin, Fintype.card_coe] at hcard
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (sq_nonneg r)).trans hs

include c

theorem opposed (b : Chart lift q raw (fun i j => d (rep i) (rep j)) l r C) :
    Opposite L R rep d (sep (period ζ n k) C ε r) := by
  intro w z v i hi j hj
  obtain ⟨h1,h2,h3⟩ := (h.strips w).opposed (h.left w z i hi) (h.right w v j hj)
  exact g.cross b.pseudo ha hk h1 h2 h3 (b.direct i j).le c.factor c.rate (b.upper i j)

theorem diameter (b : Chart lift q raw (fun i j => d (rep i) (rep j)) l r C)
    (ht : ∀ i j, ∀ v ∈ L.tilesOf i j, ∀ w ∈ L.tilesOf i j,
      contract E he l (lift v) (lift w) ≤ period ζ n k / (1024 * loss C ε * C)) :
    BaseField.TileDiameter L rep d (sep (period ζ n k) C ε r / 1024) := by
  intro i j v hv w hw
  have hd : r * raw v w ≤ l (lift v) (lift w) := by
    rw [b.direct]
    exact le_add_of_nonneg_right (by positivity)
  exact g.close b.pseudo ha hk (h.tile_negative hv) hd c.factor c.rate
    (b.lower v w) (ht i j v hv w hw)

end Masks

end
end SFM.Sparse
