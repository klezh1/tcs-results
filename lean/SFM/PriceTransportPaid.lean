module

public import SFM.PriceTransportPolicy

/-!
# A paid transport draw on a finite menu

The sampler first measures all widths, then uses a single mixture
choice and one grid call. In particular the compiler does not
evaluate one grid per possible branch of the mixture.
-/

@[expose] public section
namespace SFM.PriceTransport.Pilot

open Finset MeasuredSample Pass Path Interleave
open scoped Classical
noncomputable section

variable {α ι I : Type} [DecidableEq α] [Fintype α] [DecidableEq ι] [Fintype ι]
    {h : History α} (p : Pilot ι) (A : ι → Finset α) (P : Finset α) (u v : List ι)
    (π : ι → I) (x : I)

def parents (j : p.Step) := state p.mask (order u v j.2) j.1

def raw (j : p.Step) (z : Option (ι × ι)) (f : Table α) :=
  multiplier A P (p.parents u v j) (p.mask j.1) id (sign j.2) f z /
    p.terms A P u v j f * Mixture.total p.unit (p.terms A P u v) f

omit [Fintype α] [Fintype ι] in
theorem raw_eq (j : p.Step) (z : Option (ι × ι)) (f : Table α) (hu : u.Perm v)
    (hm : p.terms A P u v j f ≠ 0) :
    p.raw A P u v j z f = (sign j.2 * keep (p.parents u v j) z / p.radius j.1) *
      p.cap A P u f := by
  rw [raw, multiplier, p.total A P u v id hu]
  change sign j.2 * volume A P (p.parents u v j) (p.mask j.1) f * keep (p.parents u v j) z /
    (p.radius j.1 * volume A P (p.parents u v j) (p.mask j.1) f) * p.cap A P u f = _
  have hn : volume A P (p.parents u v j) (p.mask j.1) f ≠ 0 :=
    fun he => hm (mul_eq_zero_of_right _ he)
  rw [mul_right_comm, mul_div_mul_right _ _ hn]

omit [Fintype ι] in
theorem raw_measured (hr : p.Rational) (hh : p.reads A P u ⊆ h) (hu : u.Perm v)
    (j : p.Step) (z : Option (ι × ι)) : Measured h (p.raw A P u v j z) := by
  obtain ⟨c,hc⟩ := hr j.1 j.1.isLt
  obtain ⟨a,ha⟩ : ∃ a : ℚ, sign j.2 * keep (p.parents u v j) z / p.radius j.1 = (a : ℝ) := by
    obtain ⟨b,hb⟩ : ∃ b : ℚ, sign j.2 = (b : ℝ) := by
      refine ⟨if j.2 then 1 else -1, ?_⟩
      simp [sign, apply_ite Rat.cast]
    obtain ⟨d,hd⟩ : ∃ d : ℚ, keep (p.parents u v j) z = (d : ℝ) := by
      cases z with
      | none => exact ⟨0,by simp [keep]⟩
      | some z =>
        rw [keep]
        split
        · exact ⟨1,by simp⟩
        · exact ⟨0,by simp⟩
    exact ⟨b * d / c, by rw [hb,hd,hc,Rat.cast_div,Rat.cast_mul]⟩
  have hm := p.term_measured A P u v hr hh hu j
  have hz : Public h (fun f => p.terms A P u v j f = 0) := by
    simpa only [le_antisymm_iff] using (hm.le (Measured.zero h)).map₂
      ((Measured.zero h).le hm) And
  have he : p.raw A P u v j z = fun f =>
      if p.terms A P u v j f = 0 then 0 else (a : ℝ) * p.cap A P u f := by
    funext f
    split
    · next he => rw [raw, he, div_zero, zero_mul]
    · next he => rw [p.raw_eq A P u v _ _ _ hu he, ha]
  rw [he]
  exact Measured.branch hz (Measured.zero h) ((p.cap_measured A P u hr hh).scale a)

def emit (j : p.Step) (z : Option (ι × ι)) : Goal α (Reading I) :=
  fun f g => g ((Pass.l π x z,Pass.r π x z), p.raw A P u v j z f)

omit [Fintype α] in
theorem branch_law (j : p.Step) (f : Table α) (g : Reading I → ℝ) :
    Mixture.branch (p.parts A P u v π x) p.unit (p.terms A P u v) j f g =
      SampleGrid.Program.mean f (fun z => p.emit A P u v π x j z f g)
        (Pass.program A P (p.parents u v j) (p.mask j.1)) := by
  let H (z : Option (ι × ι)) :=
    law f (Pass.program A P (p.parents u v j) (p.mask j.1)) z * p.emit A P u v π x j z f g
  exact ((Fintype.equivFin (Option (ι × ι))).symm.sum_comp H).trans
    (law_mean _ _ (fun z => p.emit A P u v π x j z f g))

variable (hr : p.Rational) (hh : p.reads A P u ⊆ h)
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hu : u.Perm v) {d : ℕ}
    (hl : u.length ≤ 2^d)

include hr hh ha hu hl in
theorem branch_paid (j : p.Step) :
    Compiles h (8*d+4) (reader α I)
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
  have hp := (Builds.grid (h := h) A P (Pass.disjoint A ws m ha)).mono
    (show 4 * SampleGrid.depth (front ws m) (back ws m) + 4 ≤ 8*d+4 by omega)
  refine (hp.continue_fixed (q' := 0) (D := reader α I) (v := p.emit A P u v π x j)
    (fun _ he z => return_pair ((p.raw_measured A P u v hr hh hu j z).mono he))).congr ?_
  exact fun f _ g => (p.branch_law A P u v π x j f g).symm

variable (record : Table α → p.Outcome → ℕ)

include hr hh ha hu hl in
theorem paid :
    Compiles h (8*d+4) (reader α I) (p.draw A P u v π x id record).payoff :=
  Mixture.compile _ _ _ x record
    (p.weight_measured A P u v hr hh hu) (p.weight_nonneg A P u v ha)
    (p.branch_paid A P u v π x hr hh ha hu hl)

include hr ha hu hl in
theorem compile :
    Compiles h (8*d+4 + 4*p.len) (reader α I) (p.draw A P u v π x id record).payoff := by
  rw [← p.reads_length A P u]
  exact read_list (p.reads A P u) (p.paid A P u v π x hr (List.subset_append_left _ h) ha hu hl record)

end
end SFM.PriceTransport.Pilot
