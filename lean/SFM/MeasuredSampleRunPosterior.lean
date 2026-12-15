module

public import SFM.MeasuredSampleRunLaw

/-!
# A subroutine on the actual posterior at its launch

Summing the cylinder identity over all words gives arbitrary block
statistics. Specializing to a policy slot gives its true conditional
experiment, including the transcript on the last batch before cutoff.
The caller may read the updated frame at the end of the block.
-/

@[expose] public section
namespace SFM.MeasuredSample.Run

open Finset Kernels PolicyTrace Prior
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y Z ι B σ : Type} {S : List Q → Type}
    [Fintype ι] [Fintype R] [Fintype B]
    {h : List Q} {q b t k T : ℕ}
    (P : Problem Ω Code Q A R Y S)

def segment (t k : ℕ) (u : Point ι R B T) : List (Letter R B) :=
  ((List.ofFn u.2).drop t).take k

omit [Fintype ι] [Fintype R] [Fintype B] in
theorem segment_length (hk : t + k ≤ T) (u : Point ι R B T) :
    (segment t k u).length = k := by
  simp only [segment, List.length_take, List.length_drop, List.length_ofFn]
  omega

private theorem sum_word {l : List (Letter R B)} (hl : l.length = k)
    (g : List (Letter R B) → ℝ) :
    (∑ u : Word R B k, if l = List.ofFn u then g (List.ofFn u) else 0) = g l := by
  subst k
  rw [sum_eq_single_of_mem l.get (mem_univ _)]
  · simp [List.ofFn_get]
  · intro u _ hu
    exact ite_eq_right (fun he => hu (List.ofFn_injective (he.symm.trans (List.ofFn_get l).symm)))

/-- The law of the next block given a positive prefix in any machine. -/
theorem block_distribution (M : Machine ι Q R Y B σ S) (π : Law Ω ι) (z : σ)
    (a : Point ι R B T) (ht : t ≤ T) (ha : 0 < (M.law P π z T).p a)
    (hk : t + k ≤ T) (g : ι → List (Letter R B) → ℝ) :
    let cfg := M.finish z [] ((List.ofFn a.2).take t)
    Resample.posterior (M.law P π z T) ((M.history P π z T).info t)
      (fun u => g u.1 (segment t k u)) a =
      ∑ i, (M.atNode P π z a ht ha).p i *
        ∑ r : Word R B k, M.likelihood P π.sample cfg.1 cfg.2 i (List.ofFn r) * g i (List.ofFn r) := by
  let E := fun (r : Word R B k) (u : Point ι R B T) =>
    if segment t k u = List.ofFn r then g u.1 (List.ofFn r) else 0
  have hd (u : Point ι R B T) : g u.1 (segment t k u) = ∑ r, E r u :=
    (sum_word (segment_length hk u) (g u.1)).symm
  calc
    _ = ∑ r, Resample.posterior (M.law P π z T) ((M.history P π z T).info t) (E r) a := by
      simp only [Resample.posterior, hd, mul_sum]
      rw [sum_comm]
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm (s := (univ : Finset ι))]
      refine sum_congr rfl fun r _ => ?_
      have hr : t + (List.ofFn r).length ≤ T := by simpa only [List.length_ofFn] using hk
      simpa only [List.length_ofFn, E, segment] using!
        M.cylinder P π z a ht ha (List.ofFn r) hr (fun i => g i (List.ofFn r))

/-- Record a statistic on the block starting in the public launch state. -/
def replay (x : ι → Ω) (F : Rule ι Q R Y B σ S) (s : State ι Q σ)
    (l : List (Letter R B)) (g : Statistic Q R B σ) : ℝ :=
  let M := F.machine P x
  let z := M.finish s s.paid l
  g l z.1.data z.2 (M.calls s s.paid l) (M.passes s s.paid l)

variable {F : Rule ι Q R Y B σ S} {put : ℕ → Frame Q R Z S → σ}
    (π : Law Ω ι) (z : σ)

/-- A posterior test can be evaluated on the same block that actually
runs in the prior strategy. No positive mass condition is imposed on
rows outside the reached posterior support. -/
theorem Executes.conditional (hf : Executes F put) (valid : Code → Z → Prop)
    (a : Point ι R B T) (ht : t ≤ T)
    (ha : 0 < ((F.machine P π.sample).law P π (State.initial π z) T).p a)
    (hk : t + k ≤ T) (l : List (Step Q R S)) (p : Policy Q R Z S h q b)
    (hp : steps p ≤ k) (w : ι → ℝ)
    (he : F.read P π z ((List.ofFn a.2).take t) = launch put k l p w)
    (g : ι → Statistic Q R B σ) :
    let M := F.machine P π.sample
    let u := State.initial (Q := Q) π z
    Resample.posterior (M.law P π u T) ((M.history P π u T).info t)
      (fun j => replay P π.sample F (launch put k l p w) (segment t k j) (g j.1)) a =
      ∑ i, (M.atNode P π u a ht ha).p i *
        (trial (withAnswer P valid) (π.sample i) p).mean (terminal put k l h (g i)) := by
  let u := State.initial (Q := Q) π z
  let M := F.machine P π.sample
  let prefixWord := (List.ofFn a.2).take t
  let s := launch put k l p w
  have hcfg : M.finish u [] prefixWord = (s, s.paid) :=
    Prod.ext he ((F.finish_state P π.sample u prefixWord).1.symm.trans (congrArg State.paid he))
  have hpos : s.positive := by
    unfold s
    rw [← he]
    exact F.read_positive P π z a ht ha
  dsimp only
  rw [block_distribution P _ _ _ a ht ha hk
    (fun i r => replay P π.sample F s r (g i))]
  change (∑ i, (M.atNode P π u a ht ha).p i *
    ∑ r : Word R B k, M.likelihood P π.sample (M.finish u [] prefixWord).1
      (M.finish u [] prefixWord).2 i (List.ofFn r) *
      replay P π.sample F s (List.ofFn r) (g i)) = _
  rw [hcfg]
  apply sum_congr rfl
  intro i _
  rcases (M.atNode P π u a ht ha).nonneg i |>.eq_or_lt with hz | hi
  · rw [← hz, zero_mul, zero_mul]
  have hwi : 0 < w i := by
    have he' : w i = M.weights P π u prefixWord i :=
      (congrArg (fun s => s.weight i) he).symm.trans (F.read_weight P π z prefixWord i)
    rw [he']
    exact (div_pos_iff_of_pos_right (M.positive P π u a ht ha)).mp hi
  exact congrArg ((M.atNode P π u a ht ha).p i * ·)
    (hf.block P π.sample valid k l p hp w hpos.1 i hwi (g i))

end
end SFM.MeasuredSample.Run
