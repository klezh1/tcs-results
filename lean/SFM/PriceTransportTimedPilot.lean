module

public import SFM.PriceTransportTimedChoice
public import SFM.MeasuredSampleTimedBuildsGrid

/-!
# Signal count of the difference pilot

One ratio per promotion depth and two branches per pilot step
suffice in addition to each query budget.
-/

@[expose] public section
namespace SFM.PriceTransport.Pilot

open Finset MeasuredSample Pass SFM.PriceTransport.Path Interleave
open scoped Classical
noncomputable section

variable {α ι I : Type} [DecidableEq α] [Fintype α] [DecidableEq ι] [Fintype ι]
    {h : History α} (p : Pilot ι) (A : ι → Finset α) (P : Finset α) (u v : List ι)
    (π : ι → I) (x : I)

variable (hr : p.Rational) (hh : p.reads A P u ⊆ h)
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hu : u.Perm v) {d : ℕ}
    (hl : u.length ≤ 2^d)

include hr hh ha hu hl in
theorem timed_branch (j : p.Step) :
    Timed h (8*d+4) (2*d) (reader α I)
      (Mixture.branch (p.parts A P u v π x) p.unit (p.terms A P u v) j) := by
  let ws := p.parents u v j
  let m := p.mask j.1
  have hx : ws.flatten.length ≤ 2^d := by
    rw [show ws.flatten.length = (order u v j.2).length from (perm _ _ _).length_eq]
    unfold order
    split
    · exact hl
    · rw [← hu.length_eq]; exact hl
  have hdep : SampleGrid.depth (front ws m) (back ws m) ≤ 2 * d := by
    rw [SampleGrid.depth, two_mul]
    exact Nat.add_le_add
      (Nat.clog_le_of_le_pow ((List.length_filter_le _ _).trans hx))
      (Nat.clog_le_of_le_pow ((List.length_filter_le _ _).trans hx))
  have hp := (TimedBuilds.grid (h := h) A P (Pass.disjoint A ws m ha)).mono
    (show 4 * SampleGrid.depth (front ws m) (back ws m) + 4 ≤ 8*d+4 by omega) hdep
  refine (hp.continue_fixed (q' := 0) (b' := 0) (D := reader α I) (v := p.emit A P u v π x j)
    (fun _ he z => timed_pair ((p.raw_measured A P u v hr hh hu j z).mono he))).congr ?_
  exact fun f _ g => (p.branch_law A P u v π x j f g).symm

variable (record : Table α → p.Outcome → ℕ)

include hr hh ha hu hl in
theorem timed_paid :
    Timed h (8*d+4) (2*d + 2*p.len) (reader α I) (p.draw A P u v π x id record).payoff := by
  rw [show 2*p.len = Fintype.card p.Step by simp [Step,Nat.mul_comm]]
  exact Mixture.timed _ _ _ x record
    (p.weight_measured A P u v hr hh hu) (p.weight_nonneg A P u v ha)
    (p.timed_branch A P u v π x hr hh ha hu hl)

include hr ha hu hl in
theorem timed :
    Timed h (8*d+4 + 4*p.len) (2*d + 2*p.len) (reader α I) (p.draw A P u v π x id record).payoff := by
  rw [← p.reads_length A P u]
  exact timed_read (p.reads A P u) (p.timed_paid A P u v π x hr (List.subset_append_left _ h) ha hu hl record)

end
end SFM.PriceTransport.Pilot

