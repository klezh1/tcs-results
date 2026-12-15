module

public import SFM.MeasuredSamplePortion

/-!
# Adding two measured signed marks

A cap-proportional choice with a single output magnitude realizes the
sum of the two signed moments. Both moments vanish at zero total cap.
The query bound is the larger of the two branch bounds.
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh

open Finset PriceTransport
open scoped Classical
noncomputable section

variable {α ι : Type}

abbrev Scalar (α ι : Type) := Goal α (Bucket.Mark ι)

def join (A B : Table α → ℝ) (v w : Scalar α ι) : Scalar α ι :=
  Marks.mix univ (fun t : Bool => if t then A else B) (fun t => if t then v else w)

variable [Fintype α] [DecidableEq α] {h : History α} {q d : ℕ}
    {A B : Table α → ℝ} {v w : Scalar α ι}

structure Piece (h : History α) (q : ℕ) (A : Table α → ℝ) (v : Scalar α ι) : Prop where
  measured : Measured h A
  nonneg : ∀ f, IsSubmodular f → 0 ≤ A f
  paid : Compiles h q (discrete α (Bucket.Mark ι)) v

namespace Piece

theorem extend (hv : Piece h q A v) {l : History α} (hl : h ⊆ l) : Piece l q A v :=
  ⟨hv.measured.mono hl, hv.nonneg, hv.paid.extend hl⟩

theorem mono (hv : Piece h q A v) (hd : q ≤ d) : Piece h d A v :=
  ⟨hv.measured, hv.nonneg, hv.paid.mono hd⟩

theorem add (hv : Piece h q A v) (hw : Piece h d B w) :
    Piece h (max q d) (fun f => A f + B f) (join A B v w) := by
  refine ⟨hv.measured.add hw.measured,
    fun f hf => add_nonneg (hv.nonneg f hf) (hw.nonneg f hf), ?_⟩
  apply Marks.compile
  · intro t _
    cases t
    · exact hw.measured
    · exact hv.measured
  · intro f hf t _
    cases t
    · exact hw.nonneg f hf
    · exact hv.nonneg f hf
  · intro t _
    cases t
    · exact hw.paid.mono (le_max_right _ _)
    · exact hv.paid.mono (le_max_left _ _)

variable [Fintype ι] [DecidableEq ι] {f : Table α}

theorem add_moment (hv : Piece h q A v) (hw : Piece h d B w)
    (hf : IsSubmodular f) (i : ι) :
    join A B v w f (Bucket.value (A f + B f) i) =
      v f (Bucket.value (A f) i) + w f (Bucket.value (B f) i) := by
  have hm := realized (hv.add hw).paid hf
  unfold join at hm
  have hn : ∀ t ∈ (univ : Finset Bool), 0 ≤ (if t then A else B) f := by
    intro t _
    cases t
    · exact hw.nonneg f hf
    · exact hv.nonneg f hf
  have hr : ∀ t ∈ (univ : Finset Bool), Realized (if t then v else w) f := by
    intro t _
    cases t
    · exact realized hw.paid hf
    · exact realized hv.paid hf
  simpa only [join, Marks.total, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte] using
    Marks.moment hn hr hm i

end Piece
end
end SFM.MeasuredSample.Mesh

