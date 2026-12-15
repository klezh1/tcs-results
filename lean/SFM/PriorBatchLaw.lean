module

public import SFM.PriorBatchGuards

/-!
# Local expectations at commitment

No future check, branch survival or budget condition is imposed. Thus
a launch estimate applies even when a failure at the end of the batch
makes its completed output unusable.
-/

@[expose] public section
namespace SFM.InformationCost.Macro
open Finset Prior Movement Budget
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] {T t : ℕ}
    (P : Kernels.Problem Ω Code Q A R Y S) (M : Macro ι Q R Y B σ τ S)
    (π : Kernels.Law Ω ι) (z : σ)

open Resample Information RelativeGain
variable [Fintype R]

def batchLaw (r : State ι Q σ) (hr : r.positive) :=
  let p := M.offer r hr
  trialLaw P π.sample p.pilot p.localState r.paid (r.rows hr) p.length

def report (r : State ι Q σ) (hr : r.positive)
    (f : ι → List (Letter R B) → ℝ) : ℝ :=
  Movement.avg (M.batchLaw P π r hr) (fun w => f w.1 (List.ofFn w.2))

theorem report_at (a : Point ι R B T) (ha : 0 < (M.history P π z T).μ.p a)
    (r : State ι Q σ) (hr : r.positive)
    (he : M.node P π z T t a = start r)
    (hk : t + (M.offer r hr).length ≤ T)
    (f : ι → List (Letter R B) → ℝ) :
    posterior (M.history P π z T).μ ((M.history P π z T).info t)
      (fun w => f w.1 (((List.ofFn w.2).drop t).take (M.offer r hr).length)) a =
      M.report P π r hr f := by
  let H := M.history P π z T
  let u : Stop H := ⟨fun _ => t, fun _ _ _ _ _ => rfl⟩
  let F := M.rule P π.sample
  let k := (M.offer r hr).length
  have ht : t ≤ T := (Nat.le_add_right _ _).trans hk
  have hp := trial_projection P (F.machine P π.sample) π (State.initial π (.ready z)) u a ha
    (show u.time a + k ≤ T from hk)
  have he' : F.read P π (.ready z) ((List.ofFn a.2).take t) = start r := he
  have hx : nextLaw P F π (.ready z) ((List.ofFn a.2).take t)
      (F.read_positive P π (.ready z) a ht ha) k = M.batchLaw P π r hr := by
    let h := ((List.ofFn a.2).take t)
    have hs : (F.read P π (.ready z) h).rows (F.read_positive P π (.ready z) a ht ha)
        = r.rows hr := by
      unfold State.rows
      congr 1
      funext i
      simp only [State.mass, h, he']
      rfl
    unfold h at hs
    unfold nextLaw
    dsimp only
    rw [hs,he']
    exact M.trial P π.sample (start r) hr
  have hg : localTrial P (F.machine P π.sample) π (State.initial π (.ready z)) a
      (show u.time a ≤ T from ht) ha k = M.batchLaw P π r hr :=
    (nextLaw_eq P F π (.ready z) T a ht ha k).symm.trans hx
  rw [hg] at hp
  have h := hp (fun w => f w.1 (List.ofFn w.2))
  simp only [segment_list, Movement.avg, startLaw, Stop.row] at h
  exact h

end
end SFM.InformationCost.Macro
