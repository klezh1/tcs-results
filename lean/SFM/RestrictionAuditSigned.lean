module

public import SFM.PriceTransportPolicy
public import SFM.RelativeGainMixture

/-!
# A public word for a measured pair

The transcript contains the endpoints but need not contain the sampled
real coefficient. Preserve the entire transcript as the observation.
An impossible path or a diagonal pair contributes zero to every signed
price coordinate, so either may be given coefficient zero.
-/

@[expose] public section
namespace SFM.RestrictionAudit
open Finset PriceTransport Slab Resample Movement RelativeGain
open scoped Classical
noncomputable section

structure Signed (Ω I W : Type) [Fintype W] where
  law : Ω → Resample.Law W
  ends : W → I × I
  coeff : Ω → W → ℝ

namespace Signed
variable {Ω I W α : Type} [Fintype W] (P : Signed Ω I W)
    {ν : SlabSlack.Law Ω} {x : Ω → MeasuredSample.Table α}
    {d : PairDraw (MeasuredSample.Table α) I}

def adjust (o : Ω) (w : W) :=
  if (P.law o).p w = 0 ∨ (P.ends w).1 = (P.ends w).2 then 0 else P.coeff o w

def draw : PairDraw Ω I :=
  PairDraw.make (fun o => (P.law o).p) (fun _ w => ((Fintype.equivFin W) w).val)
    (fun _ w => (P.ends w).1) (fun _ w => (P.ends w).2) P.adjust

theorem valid (ν : SlabSlack.Law Ω) : P.draw.Valid ν :=
  PairDraw.valid_make _ _ _ _ _ (fun o _ => (P.law o).nonneg) (fun o _ => (P.law o).total)

def Agrees (ν : SlabSlack.Law Ω) (x : Ω → MeasuredSample.Table α)
    (d : PairDraw (MeasuredSample.Table α) I) : Prop :=
  ∀ o ∈ ν.support, ∀ g, avg (P.law o) (fun w => g (P.ends w,P.coeff o w)) = d.payoff (x o) g

variable {P}

theorem Agrees.mean [DecidableEq I] (h : P.Agrees ν x d) (o : Ω) (ho : o ∈ ν.support) (i : I) :
    P.draw.mean o i = d.mean (x o) i := by
  rw [draw, PairDraw.mean_make]
  refine Eq.trans ?_ (h o ho (fun z => signedPair z.1.1 z.1.2 z.2 i))
  apply sum_congr rfl
  intro w _
  by_cases hp : (P.law o).p w = 0
  · simp [hp]
  by_cases he : (P.ends w).1 = (P.ends w).2
  · simp [signedPair, he]
  simp only [adjust, hp, he, ↓reduceIte, or_self]

/-- Even though the sampler is specified through expected payoffs,
the indicator of a violation transfers a cap to each possible outcome. -/
theorem Agrees.pos_cap (h : P.Agrees ν x d) (D : I → I → ℝ) {M : ℝ}
    {o : Ω} (ho : o ∈ ν.support)
    (hc : ∀ j, |d.coeff (x o) j| * D (d.left (x o) j) (d.right (x o) j) ≤ M)
    {w : W} (hw : 0 < (P.law o).p w) :
    |P.coeff o w| * D (P.ends w).1 (P.ends w).2 ≤ M := by
  let g : Reading I → ℝ := fun z => if |z.2| * D z.1.1 z.1.2 ≤ M then 0 else 1
  have hz : d.payoff (x o) g = 0 := by
    apply sum_eq_zero
    intro j _
    simp [g,PairDraw.output,hc]
  have he := (h o ho g).trans hz
  by_contra hn
  have hp : 0 < avg (P.law o) (fun v => g (P.ends v,P.coeff o v)) := by
    apply sum_pos'
    · intro i _
      exact mul_nonneg ((P.law o).nonneg i) (by simp only [g]; split <;> norm_num)
    · exact ⟨w,mem_univ _,by simpa [g,hn] using hw⟩
  exact hp.ne' he

theorem Agrees.cap (h : P.Agrees ν x d) (D : I → I → ℝ) {M : ℝ}
    {o : Ω} (ho : o ∈ ν.support) (hm : 0 ≤ M)
    (hc : ∀ j, |d.coeff (x o) j| * D (d.left (x o) j) (d.right (x o) j) ≤ M)
    (j : Fin P.draw.n) :
    |P.draw.coeff o j| * D (P.draw.left o j) (P.draw.right o j) ≤ M := by
  let w := (Fintype.equivFin W).symm j
  change |P.adjust o w| * D (P.ends w).1 (P.ends w).2 ≤ M
  unfold adjust
  split
  · simpa using hm
  next ha => exact h.pos_cap D ho hc (lt_of_le_of_ne ((P.law o).nonneg w)
    (Ne.symm fun he => ha (.inl he)))

variable (P) [Fintype Ω] (π : Resample.Law Ω) (G : Ω → Prop) (hG : 0 < prob π.p G)

/-- Retaining rows in the ordinary law or drawing words from the
retained law yields identical event probabilities and word fibers. -/
def coupling [DecidableEq I] (θ : Ω → ℝ) :
    Coupling (P.draw.signal (P.valid (Channel.restrict π G hG)) θ)
      (combine π P.law) Prod.snd (fun a => G a.1) where
  map a := (a.1,(Fintype.equivFin W).symm a.2)
  partition a b _ _ := by
    change ((Fintype.equivFin W) ((Fintype.equivFin W).symm a.2)).val =
      ((Fintype.equivFin W) ((Fintype.equivFin W).symm b.2)).val ↔
      (Fintype.equivFin W).symm a.2 = (Fintype.equivFin W).symm b.2
    rw [← Fin.ext_iff]
    exact (Fintype.equivFin W).injective.eq_iff
  law f := by
    rw [avg, Fintype.sum_prod_type, retained, (combine_fst π P.law).probability G,
      avg, Fintype.sum_prod_type]
    refine (sum_congr rfl (fun o _ => (Fintype.equivFin W).symm.sum_comp
      (fun w => (π.p o.val / prob π.p G) * (P.law o.val).p w * f (o.val,w)))).trans ?_
    refine (sum_coe_sort (Channel.restrict π G hG).support
      (fun o => ∑ w, (π.p o / prob π.p G) * (P.law o).p w * f (o,w))).trans ?_
    simp only [Channel.restrict, combine]
    rw [sum_filter, sum_div]
    apply sum_congr rfl
    intro o _
    by_cases ho : G o
    · simp only [ho, ite_true, flag, one_mul, sum_div, div_mul_eq_mul_div]
    · simp [flag, ho]

end Signed

end
end SFM.RestrictionAudit
