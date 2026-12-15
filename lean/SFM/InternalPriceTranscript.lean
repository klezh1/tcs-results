module

public import SFM.InternalPriceTests
public import SFM.RelativeGainMixture

/-!
# Keeping an entire internal experiment

Several traces may return the same index. The pricing proof uses its
marginal law, whereas the ordinary potential is evaluated on the entire
trace. No requirement on the marginal is imposed outside retained rows.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Slab SlabSlack Movement RelativeGain PriceTransport
open scoped Classical
noncomputable section

variable {Ω I K W : Type*} {ν : SlabSlack.Law Ω} [Fintype K] [Fintype W]

structure Transcript (d : Draw ν I K) (W : Type*) [Fintype W] where
  law : Ω → Resample.Law W
  index : W → K
  follows : ∀ o ∈ ν.support, ∀ g : K → ℝ,
    avg (law o) (fun w => g (index w)) = ∑ i, d.prob o i * g i

namespace Transcript
variable {d : Draw ν I K} (P : Transcript d W)

def draw : Draw ν I W where
  prob o := (P.law o).p
  nonneg o _ := (P.law o).nonneg
  total o _ := (P.law o).total
  price o w := d.price o (P.index w)

def emission : Emission P.draw :=
  Emission.same P.draw (fun _ w => (Fintype.equivFin W w).val)
    (fun o => (P.law o).nonneg) (fun o => (P.law o).total)

theorem positive {o : Ω} (ho : o ∈ ν.support) {w : W} (hw : 0 < (P.law o).p w) :
    0 < d.prob o (P.index w) := by
  have hs := P.follows o ho (fun i => if i = P.index w then 1 else 0)
  simp only [avg, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at hs
  rw [← hs]
  exact sum_pos' (fun i _ => by split <;> simp [(P.law o).nonneg]) ⟨w, mem_univ _, by simpa using hw⟩

theorem spec [Fintype I] {θ : Ω → ℝ} {y : Ω → I → ℝ} {c : ℝ}
    (hd : d.Spec θ y c) : P.draw.Spec θ y c where
  exactMean o ho := by
    funext i
    exact (P.follows o ho (fun a => d.price o a i)).trans (congrFun (hd.exactMean o ho) i)
  bound o ho w hw := hd.bound o ho _ (P.positive ho hw)

variable (θ : Ω → ℝ)

def Shows {c : ℝ} (g : Draw.Grid c) : Prop :=
  ∀ o ∈ ν.support, ∀ u ∈ ν.support, ∀ w, 0 < (P.law o).p w → 0 < (P.law u).p w →
    ∀ i, ∀ l : ℕ, l ≤ g.m →
      (d.price o (P.index w) i - (g.a + l * g.δ) * θ o ≤ 0 ↔
        d.price u (P.index w) i - (g.a + l * g.δ) * θ u ≤ 0)

theorem resolves {c : ℝ} {g : Draw.Grid c} (h : P.Shows θ g) :
    P.draw.Resolves θ g P.emission.record := by
  intro o ho u hu j k hj hk he
  have h' : j = k := (Fintype.equivFin W).injective (Fin.ext he)
  subst k
  exact h o ho u hu _ hj hk

variable [Fintype Ω] (π : Resample.Law Ω)

def unpack (x : (P.emission.channel θ).State) := (x.1, (Fintype.equivFin W).symm x.2)

theorem projects :
    Projects (combine π P.law) ((P.emission.channel θ).full π) (P.unpack θ) := by
  intro f
  simp only [avg, Fintype.sum_prod_type]
  refine sum_congr rfl fun o _ => ?_
  exact (Fintype.equivFin W).symm.sum_comp (fun w => π.p o * (P.law o).p w * f (o,w))

theorem gain {U V : Type*} [Fintype U] [Fintype V] {Z : U → Type*}
    [∀ i, Fintype (Z i)] (X : V → Ω → Bool) (R : Records Ω U Z) (b n : ℝ) :
    decrease ((P.emission.channel θ).full π) (P.emission.channel θ).observe
      (bits Prod.fst X) (pull Prod.fst R) b n =
      decrease (combine π P.law) Prod.snd (bits Prod.fst X) (pull Prod.fst R) b n := by
  apply (P.projects θ π).decrease_eq (bits Prod.fst X) (pull Prod.fst R) b n Prod.snd
  intro x y _ _
  change (Fintype.equivFin W (P.unpack θ x).2).val =
      (Fintype.equivFin W (P.unpack θ y).2).val ↔ (P.unpack θ x).2 = (P.unpack θ y).2
  exact ⟨fun h => (Fintype.equivFin W).injective (Fin.ext h), fun h =>
    congrArg (fun w => (Fintype.equivFin W w).val) h⟩

end Transcript
end
end SFM.InternalPrice
