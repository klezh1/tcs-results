module

public import SFM.InternalPriceObserve
public import SFM.InternalPriceGain

/-!
# Recording a sign with a selected coordinate

The sign is read on the selected branch. It is legitimate to record
the sign, then erase it from the index used in the pricing identity.
The full physical trace remains the observation for the ordinary gain.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Slab SlabSlack Movement
open scoped Classical
noncomputable section

variable {Ω I K W : Type*} [Fintype K] {ν : SlabSlack.Law Ω} (d : Draw ν I K)
  (bit : Ω → K → Bool)

namespace Draw

def tagged : Draw ν I (K × Bool) where
  prob o j := if j.2 = bit o j.1 then d.prob o j.1 else 0
  nonneg o ho j := by split; exacts [d.nonneg o ho j.1, le_rfl]
  total o ho := by
    rw [Fintype.sum_prod_type]
    simp only [sum_ite_eq', mem_univ, ite_true, d.total o ho]
  price o j := d.price o j.1

theorem tagged_mean (o : Ω) (f : K × Bool → ℝ) :
    ∑ z, (d.tagged bit).prob o z * f z = ∑ j, d.prob o j * f (j, bit o j) := by
  rw [Fintype.sum_prod_type]
  simp only [tagged, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

theorem tagged_pos {o : Ω} {j : K × Bool} (hj : 0 < (d.tagged bit).prob o j) :
    j.2 = bit o j.1 := by
  by_contra h
  simp [tagged, h] at hj

end Draw

namespace Transcript

variable {d bit} [Fintype W] (P : Transcript (d.tagged bit) W)

def untag : Transcript d W where
  law := P.law
  index w := (P.index w).1
  follows o ho g := (P.follows o ho (fun z => g z.1)).trans
    (d.tagged_mean bit o (fun z => g z.1))

theorem sign {o : Ω} (ho : o ∈ ν.support) {w : W} (hw : 0 < (P.law o).p w) :
    (P.index w).2 = bit o (P.untag.index w) :=
  d.tagged_pos bit (P.positive ho hw)

theorem untag_shows {θ : Ω → ℝ} {c : ℝ} {g : Draw.Grid c} (hs : P.Shows θ g) :
    P.untag.Shows θ g := hs

end Transcript
end
end SFM.InternalPrice
