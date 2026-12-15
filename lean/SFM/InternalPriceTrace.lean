module

public import SFM.InternalPricePhysical
public import SFM.RelativeGainStage

/-!
# The finite alphabet of actual policy traces

There are finitely many input indices and bounded bit strings. Use
their range of physical traces rather than the bit strings themselves
as the alphabet. This retains every observation and hides unused bits.
-/

@[expose] public section
namespace SFM.InternalPrice.Recorded
open Finset Kernels Movement RelativeGain MeasuredSample MeasuredSample.Run
  PolicyTrace InformationCost
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y K ι I : Type} {S : List Q → Type}
  (P : Problem Ω Code Q A R Y S)
  (x : ι → Ω) {h : List Q} {q b : ℕ} (p : Policy Q R K S h q b)

abbrev Actual := Set.range (record P x (fun _ _ => True) p)

def path (i : ι) (u : Bits b) : Actual P x p :=
  ⟨record P x (fun _ _ => True) p (i, u), ⟨(i, u), rfl⟩⟩

def toss (i : ι) : Resample.Law (Bits b) where
  p := weight (withAnswer P (fun _ _ => True)) (x i) p
  nonneg := weight_nonneg _ _ _
  total := weight_total _ _ _

variable [Fintype ι]

def traces (i : ι) := imageLaw (toss P x p i) (path P x p i)

theorem traces_mean (i : ι) (g : Actual P x p → ℝ) :
    avg (traces P x p i) g = avg (toss P x p i) (fun u => g (path P x p i u)) :=
  (image_projects _ _ g).symm

theorem traces_trial (i : ι) (g : Trace Q R K S → ℝ) :
    avg (traces P x p i) (fun w => g w.val) =
      (trial (withAnswer P (fun _ _ => True)) (x i) p).mean g := by
  rw [traces_mean]
  rfl

theorem positive {i : ι} {w : Actual P x p} (hw : 0 < (traces P x p i).p w) :
    ∃ u : Bits b, 0 < (toss P x p i).p u ∧ path P x p i u = w := by
  have hm := traces_mean P x p i (fun z => if z = w then 1 else 0)
  simp only [Movement.avg, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at hm
  rw [hm] at hw
  obtain ⟨u, _, he⟩ := exists_ne_zero_of_sum_ne_zero hw.ne'
  split at he
  · rename_i hu
    exact ⟨u, ((toss P x p i).nonneg _).lt_of_ne he.symm, hu⟩
  · exact (he rfl).elim

variable (π : Resample.Law ι)

theorem projects :
    Projects (combine π (traces P x p)) (indexLaw P x (fun _ _ => True) p π)
      (fun a => (a.1, path P x p a.1 a.2)) := by
  intro f
  rw [combine_mean]
  simp only [traces_mean]
  simp only [Movement.avg, indexLaw, toss, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem trace_gain {L U : Type} {Z : U → Type}
    [Fintype L] [Fintype U] [∀ j, Fintype (Z j)] (X : L → ι → Bool)
    (D : Records ι U Z) (c n : ℝ) :
    decrease (combine π (traces P x p)) Prod.snd (bits Prod.fst X) (pull Prod.fst D) c n =
      decrease (indexLaw P x (fun _ _ => True) p π) (record P x (fun _ _ => True) p)
        (bits Prod.fst X) (pull Prod.fst D) c n := by
  symm
  apply (projects P x p π).decrease_eq (bits Prod.fst X) (pull Prod.fst D) c n Prod.snd
  intro i j _ _
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

variable [Fintype K] {ν : SlabSlack.Law ι} (d : Draw ν I K)

def transcript (hf : ∀ i ∈ ν.support, ∀ g : K → ℝ,
    (trial (withAnswer P (fun _ _ => True)) (x i) p).mean (fun t => g t.answer) =
      ∑ j, d.prob i j * g j) : Transcript d (Actual P x p) where
  law := traces P x p
  index w := w.val.answer
  follows i hi g := (traces_trial P x p i (fun t => g t.answer)).trans (hf i hi g)

end
end SFM.InternalPrice.Recorded
