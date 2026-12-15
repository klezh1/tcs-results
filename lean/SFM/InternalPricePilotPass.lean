module

public import SFM.InternalPricePilotDraw

/-!
# Adding over all passes of one pilot

A cut draws a cell of the full rectangle. Its output is either an
admissible physical site or a discard. Each pass contributes its full
rectangle mass times its excess payoff over a discard. The sum is the
desired weighted site payoff along the entire path.
-/

@[expose] public section
namespace SFM.InternalPrice.PilotRoute
open Finset Interleave PriceTransport SampleGrid
open scoped Classical
noncomputable section

structure Cut (α ι : Type*) where
  pre : Finset α
  parts : List (List ι)
  mask : ι → Bool
  forward : Bool

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
  (A : ι → Finset α) (P : Finset α) (p : Pilot ι)
  (f : Finset α → ℝ) (g : Option (Key α ι) → ℝ)
  {u v : List ι}

namespace Cut
variable (c : Cut α ι)

def volume := Pass.volume A c.pre c.parts c.mask f

def choose : Option (ι × ι) → Option (Key α ι) :=
  if c.forward then select A c.pre c.parts c.mask
  else Option.map flip ∘ select A c.pre c.parts c.mask

def mean := Program.mean f (g ∘ c.choose A) (Pass.program A c.pre c.parts c.mask)

def earnings := c.volume A f * (c.mean A f g - g none)

def Valid := c.parts.flatten.Nodup

omit [DecidableEq ι] in
theorem nonneg (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hf : IsSubmodular f) :
    0 ≤ c.volume A f :=
  mass_nonneg hf _ (Pass.disjoint A _ _ ha)

end Cut

def cut (u v : List ι) (j : p.Step) : Cut α ι :=
  ⟨P, Path.state p.mask (Pilot.order u v j.2) j.1, p.mask j.1, j.2⟩

omit [DecidableEq α] [DecidableEq ι] in
theorem cut_valid (hu : u.Nodup) (hv : u.Perm v) (j : p.Step) :
    (cut P p u v j).Valid := by
  refine Path.nodup p.mask _ ?_ j.1
  unfold Pilot.order
  split
  · exact hu
  · exact hv.nodup_iff.mp hu

omit [DecidableEq ι] in
theorem cut_volume (hv : u.Perm v) (j : p.Step) :
    (cut P p u v j).volume A f = Pass.volume A P [u] (p.mask j.1) f := by
  refine Path.volume_eq p.mask u A P ?_ j.1 f
  unfold Pilot.order
  split
  · exact .refl _
  · exact hv.symm

omit [DecidableEq ι] in
theorem cut_bound (hv : u.Perm v) (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hf : IsSubmodular f) (d : ℝ) (hd : ∀ k < p.len, d ≤ p.radius k) :
    (∑ j : p.Step, (cut P p u v j).volume A f) * d ≤ p.cap A P u f := by
  have he := p.total A P u v id hv f
  simp only [id_eq] at he
  rw [← he, Mixture.total, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [Pilot.unit, one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hd j.1 j.1.isLt) ((cut P p u v j).nonneg A f ha hf)

omit [DecidableEq ι] in
theorem credit_stages (u : List ι) (l : ℕ) :
    credit A f g (stages A P p u l) =
      ∑ k ∈ range l, credit A f g (phase A (p.mask k) P (Path.state p.mask u k)) := by
  induction l with
  | zero => simp [stages,credit,fee]
  | succ l ih => rw [stages,credit_append,ih,sum_range_succ]

variable [Fintype ι]

theorem earnings_eq (hu : u.Nodup) (hv : u.Perm v)
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hf : IsSubmodular f) :
    ∑ j : p.Step, (cut P p u v j).earnings A f g = credit A f g (path A P p u v) := by
  rw [Fintype.sum_prod_type, path, credit_append, credit_back, credit_stages, credit_stages,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  apply congrArg₂ (· + ·)
  · exact select_law A P _ _ f g (Path.nodup p.mask u hu j) ha hf
  · exact select_law A P _ _ f (g ∘ Option.map flip)
      (Path.nodup p.mask v (hv.nodup_iff.mp hu) j) ha hf

end
end SFM.InternalPrice.PilotRoute
