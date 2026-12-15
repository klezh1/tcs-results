module

public import SFM.PriceTransportAbsolute
public import SFM.PriceTransportRational
public import SFM.LiveProgressTieEnergy

/-!
# The scalar envelope for absolute prices

At a fixed mesh its deterministic envelope has three contributions:
the active price, the cost of sorting by the number of masks, and the
widths within exact ties. A single shared finite random phase controls
their sum. The rounded public phase distribution costs a factor two.
-/

@[expose] public section
namespace SFM.PriceTransport.Mesh
open Finset Slab SlabSlack MeasuredSample Transport LiveProgress Widths Competitor SignBase
open scoped Classical
noncomputable section

variable {ι β Z W : Type} [Fintype ι] [DecidableEq ι] [LinearOrder β]
    [Fintype Z] [Fintype W] (e : ι ↪ β) (ρ q : ι → ℝ) (z : Z → ι → ℝ)
    (f : Table ι) (g : ι → ℝ) (c : W → ℝ)

def expense (n : ℕ) (t : ℝ) :=
  Travel.mass (rep e ρ (score z q) n t) g +
    CountSort.energy (allMasks (score z q) n t) f g + Ties.energy q z f c n t

def envelope (P : ℝ) (N B : ℕ) (t : ℝ) :=
  2 * B * ∑ n : Fin (N+1), scale n * (P * expense e ρ q z f g c n t)

theorem expense_nn (hf : IsSubmodular f) (hg : IsBase f g) (n : ℕ) (t : ℝ) :
    0 ≤ expense e ρ q z f g c n t := by
  refine add_nonneg (add_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
    (CountSort.energy_nonneg _ hg)) ?_
  unfold Ties.energy
  refine sum_nonneg fun k _ => sum_nonneg fun j _ => ?_
  let A := allMasks (Ties.restricted q z (c k)) n t j
  have hs := minor_submodular (Ties.labels q (c k)) hf (Folds.above q (c k)) A Aᶜ
  rw [union_compl, inter_compl] at hs
  unfold cutWidth
  unfold A at hs
  linarith only [hs]

variable {α : Type} {P : ℝ} {N B : ℕ} {t : ℝ}

theorem envelope_nn (hf : IsSubmodular f) (hg : IsBase f g) (hp : 0 ≤ P) :
    0 ≤ envelope e ρ q z f g c P N B t :=
  mul_nonneg (by positivity) (sum_nonneg fun n _ => mul_nonneg (scale_pos _).le
    (mul_nonneg hp (expense_nn e ρ q z f g c hf hg _ _)))

theorem charge_le {M : Fin (N+1) → Table α → ℝ} {x : Table α}
    (hm : ∀ n : Fin (N+1), M n x ≤ P * expense e ρ q z f g c n t) :
    charge M B x ≤ envelope e ρ q z f g c P N B t := by
  rw [charge_eq]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun n _ =>
    mul_le_mul_of_nonneg_left (hm n) (scale_pos _).le) (by positivity)

variable {D : ι → ι → ℝ} {C L : ℝ} {μ : SlabSlack.Law ℝ}
    (h : Geometry D ρ (score z q) C L) (p : Phases μ (score z q) N)
    (hc : Function.Injective c) (hf : IsSubmodular f) (he : f ∅ = 0)
    (hg : IsBase f g) (hq : lovasz f q = ∑ i, q i * g i)

def target (D : ι → ι → ℝ) (L : ℝ) :=
  (2 * (Fintype.card (Option (Bool × Z)) : ℝ) * L + 1) *
    Transport.W (Travel.cost D ρ) (balanced g) + 3 * ∑ k, centeredWidth f q (z k)

include h p hc hf he hg hq

theorem Geometry.expense {n : ℕ} (hn : n ≤ N) :
    scale n * μ.mean (expense e ρ q z f g c n) ≤ target ρ q z f g D L := by
  unfold Mesh.expense
  rw [Law.mean_add, Law.mean_add, mul_add, mul_add, signed_sum n q z h p hn he hg hq]
  have hm := h.level_mass p e g hn
  have ht := Ties.expected q z f hc hf he h.bound p hn
  unfold target
  rw [mul_assoc 2 _ L]
  linarith only [hm,ht]

theorem Geometry.envelope (hp : 0 ≤ P) :
    μ.mean (envelope e ρ q z f g c P N B) ≤
      2 * ((N : ℝ)+1) * P * B * target ρ q z f g D L := by
  unfold Mesh.envelope
  rw [Law.mean_mul]
  have hx (n : Fin (N+1)) : μ.mean (fun t =>
      scale n * (P * Mesh.expense e ρ q z f g c n t)) ≤ P * target ρ q z f g D L := by
    rw [Law.mean_mul, Law.mean_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.expense e ρ q z f g c p hc hf he hg hq
      (Nat.le_of_lt_succ n.isLt)) hp
  have hs := sum_le_sum (s := univ) fun n _ => hx n
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at hs
  calc
    _ = 2 * B * ∑ n : Fin (N+1), μ.mean (fun t =>
        scale n * (P * Mesh.expense e ρ q z f g c n t)) := by
      simp only [Law.mean, mul_sum]
      rw [sum_comm]
    _ ≤ 2 * B * (((N : ℝ)+1) * (P * target ρ q z f g D L)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

theorem Geometry.rounded (hp : 0 ≤ P) :
    (Choice.rounded μ).mean (Mesh.envelope e ρ q z f g c P N B) ≤
      4 * ((N : ℝ)+1) * P * B * target ρ q z f g D L := by
  refine (Choice.rounded_mean μ (fun _ _ => envelope_nn e ρ q z f g c hf hg hp)).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.envelope e ρ q z f g c p hc hf he hg hq hp)
    zero_le_two).trans_eq ?_
  ring

end
end SFM.PriceTransport.Mesh
