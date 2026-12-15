module
public import SFM.RelativeGainTrace

/-!
# Positive completions of a committed physical plan

The inner and outer states start from the same row weights and addresses.
Every row that survives the plan therefore has a positive trace giving
exactly the observed word. This supplies query bounds at every supported
completion without imposing a query bound on impossible continuations.
-/

@[expose] public section
namespace SFM.RelativeGain.Physical
open Finset Resample Movement InformationCost Prior MeasuredSample MeasuredSample.Run
open PolicyTrace
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y Z ι B σ τ D : Type} {S : List Q → Type}
    [Fintype B] [Fintype R] [Fintype ι] (P : Kernels.Problem Ω Code Q A R Y S)
    (x : ι → Ω) {h : List Q} {q b : ℕ} (p : Kernels.Policy Q R Z S h q b)
    {F : Rule ι Q R Y B σ S} {put : ℕ → Frame Q R Z S → σ}
    (w : ι → ℝ) (k : ℕ)
    (close : List (Letter R B) → State ι Q (State ι Q σ) → τ)
    (hf : Executes F put) (hk : steps p ≤ k+1) (hw : ∀ i, 0 ≤ w i)
    (a : D) (l : List (Letter R B)) (hl : l.length = k+1)

include hf hk hw hl

theorem finished (valid : Code → Z → Prop) {i : ι}
    (hi : 0 < ((pilot P x p F put w k close).finish P x (State.mk a h w) l).weight i) :
    let A := pilot P x p F put w k close
    let s := State.mk a h w
    let T := withAnswer P valid
    0 < w i ∧ ∃ u : Bits b, 0 < weight T (x i) p u ∧
      let z := execute T (x i) p u
      word (k+1) z.log = l ∧
      (A.last P x s l).data.data = put 0 (done (addresses h z.log) z) ∧
      (A.finish P x s l).paid = addresses h z.log ∧
      A.calls s l = calls z.log ∧ A.passes s l := by
  let M := F.machine P x
  let u := launch put (k+1) [] p w
  change 0 < w i * M.likelihood P x u h i l at hi
  have hwi : 0 < w i := (hw i).lt_of_ne fun e => hi.ne' (by rw [← e, zero_mul])
  have hm := (mul_pos_iff_of_pos_left hwi).mp hi
  have hv : 0 < M.likelihood P x u h i (List.ofFn (encode (k+1) l)) := by
    rwa [encode_list l hl]
  have he := support P x p w (k+1) hf valid hk hw hwi (encode (k+1) l) hv
  dsimp only at he
  rw [encode_list l hl] at he
  exact ⟨hwi, he⟩

theorem completion
    (hp : ((pilot P x p F put w k close).finish P x (State.mk a h w) l).positive) :
    let A := pilot P x p F put w k close
    let s := State.mk a h w
    A.calls s l ≤ q ∧ A.passes s l ∧ (A.finish P x s l).paid.length ≤ h.length + q := by
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hp.2.ne'
  obtain ⟨_, u, _, _, _, he, hc, hpass⟩ :=
    finished P x p w k close hf hk hw a l hl (fun _ _ => True) ((hp.1 i).lt_of_ne hi.symm)
  have bound := (follows (withAnswer P (fun _ _ => True)) (x i) p u).caps.1
  exact ⟨hc.le.trans bound, hpass, by rw [he, addresses_length]; exact Nat.add_le_add_left bound _⟩

end
end SFM.RelativeGain.Physical
