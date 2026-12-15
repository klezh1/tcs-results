module
public import SFM.RelativeGainPhysical

/-!
# Supports of physical plans

Every supported batch word comes from a positive physical trace. The
decoded trace contains the actual signs and bits, the paid list at
completion, the exact number of calls and a successful padding check.
No probability is attributed to guessed words outside the policy.
-/

@[expose] public section
namespace SFM.RelativeGain.Physical
open Finset Resample Movement InformationCost Prior MeasuredSample MeasuredSample.Run
open PolicyTrace
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y Z ι B σ : Type} {S : List Q → Type}
    [Fintype B] [Fintype R] [Fintype ι] (P : Kernels.Problem Ω Code Q A R Y S)
    (x : ι → Ω) {h : List Q} {q b : ℕ} (p : Kernels.Policy Q R Z S h q b)
    {F : Rule ι Q R Y B σ S} {put : ℕ → Frame Q R Z S → σ}
    (w : ι → ℝ) (k : ℕ)

theorem support (hf : Executes F put) (valid : Code → Z → Prop)
    (hk : steps p ≤ k) (hw : ∀ i, 0 ≤ w i) {i : ι} (hi : 0 < w i)
    (v : Word R B k)
    (hv : 0 < (F.machine P x).likelihood P x (launch put k [] p w) h i (List.ofFn v)) :
    let T := withAnswer P valid
    let z := launch put k [] p w
    let M := F.machine P x
    let l := List.ofFn v
    ∃ u : Bits b, 0 < weight T (x i) p u ∧
      let a := execute T (x i) p u
      word k a.log = l ∧ (M.finish z h l).1.data = put 0 (done (addresses h a.log) a) ∧
      (M.finish z h l).2 = addresses h a.log ∧ M.calls z h l = calls a.log ∧
      M.passes z h l := by
  let z := launch put k [] p w
  let M := F.machine P x
  let l := List.ofFn v
  let g : Statistic Q R B σ := fun r a j c pass =>
    if r = l ∧ a = (M.finish z h l).1.data ∧ j = (M.finish z h l).2 ∧
      c = M.calls z h l ∧ (pass ↔ M.passes z h l) then 1 else 0
  have hp : 0 < batch P x F z k i g := by
    refine sum_pos' (fun y _ => mul_nonneg (M.likelihood_nonneg _ _ _ _ _ _) ?_)
      ⟨v, mem_univ _, ?_⟩
    · unfold g
      split <;> norm_num
    · simpa only [g, l, z, M, launch, iff_self, and_self, ite_true, mul_one] using hv
  rw [hf.block P x valid k [] p hk w hw i hi] at hp
  unfold Kernels.Law.mean at hp
  obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  obtain ⟨hu, hg⟩ := mul_ne_zero_iff.mp hu
  refine ⟨u, (weight_nonneg _ _ _ _).lt_of_ne hu.symm, ?_⟩
  simp only [trial, terminal, g, List.nil_append, true_iff] at hg
  split at hg
  · rename_i hh
    exact ⟨hh.1, hh.2.1.symm, hh.2.2.1.symm, hh.2.2.2.1.symm, hh.2.2.2.2⟩
  · exact (hg rfl).elim

end
end SFM.RelativeGain.Physical
