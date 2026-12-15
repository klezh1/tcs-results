module

public import SFM.PriorRule
public import SFM.RelativeGainProjection
public import SFM.InformationCostHistory

/-!
# The likelihood law of the chosen experiment

Conditional on a public launch, project a full machine execution to its
prior row and the next k letters. This yields exactly the posterior row
law followed by the k-letter experiment, including every branch with a
late check failure or a later budget overrun. The decrease of the
potential is unchanged by this projection when the frozen words agree
on the launch fiber.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Resample Movement Information RelativeGain Prior
open scoped Classical
noncomputable section

section Agreement
variable {V L U Y : Type*} [Fintype V] [Fintype L] [Fintype U] {Z : U → Type*}
    [∀ l, Fintype (Z l)] (X : L → V → Bool) {D E : Records V U Z} (b n : ℝ)

/-- Unobserved paths of mass zero impose no consistency condition. -/
theorem energy_agree {p : V → ℝ} (hp : ∀ x, 0 ≤ p x) (hu : D.unit = E.unit)
    (he : ∀ l x, 0 < p x → D.record l x = E.record l x) :
    energy X D b n p = energy X E b n p := by
  have h (l : U) (y : Z l) : lawOf (D.record l) p y = lawOf (E.record l) p y := by
    unfold lawOf prob
    refine sum_congr rfl fun x _ => ?_
    rcases (hp x).eq_or_lt with hx | hx
    · simp [← hx]
    · simp only [flag, he l x hx]
  simp only [energy, potential, entropy, h, hu]

theorem decrease_agree (μ : Law V) (τ : V → Y) (hu : D.unit = E.unit)
    (he : ∀ l x, 0 < μ.p x → D.record l x = E.record l x) :
    decrease μ τ X D b n = decrease μ τ X E b n := by
  rw [decrease, decrease, energy_agree X b n μ.nonneg hu he]
  have h (a : V) : energy X D b n (kernel μ τ a) = energy X E b n (kernel μ τ a) := by
    refine energy_agree X b n (kernel_nonneg _ _ _) hu fun l x hx => he l x ?_
    exact lt_of_le_of_ne (μ.nonneg _) fun e => hx.ne' (by simp [kernel, ← e])
  simp only [h]

end Agreement

variable {Ω Code Q A R Y ι B σ : Type} {S : List Q → Type} {T t k : ℕ}

/-- The block has fixed length on its launch fiber. Dummy observations
can fill unused steps without affecting which outcomes are recorded. -/
def segment (hk : t+k ≤ T) (w : Word R B T) : Word R B k :=
  fun j => w ⟨t + j.val, by omega⟩

theorem segment_list (hk : t+k ≤ T) (w : Word R B T) :
    List.ofFn (segment hk w) = ((List.ofFn w).drop t).take k := by
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_take, List.length_drop, List.length_ofFn,
      min_eq_left (by omega)]
  · intro i h₁ h₂
    rw [List.getElem_ofFn, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    rfl

theorem segment_eq (hk : t+k ≤ T) (w : Word R B T) (r : Word R B k) :
    segment hk w = r ↔ ((List.ofFn w).drop t).take k = List.ofFn r := by
  rw [← segment_list hk]
  exact List.ofFn_injective.eq_iff.symm

variable [Fintype ι] [Fintype B] [Fintype R]
    (P : Kernels.Problem Ω Code Q A R Y S) (x : ι → Ω) (M : Machine ι Q R Y B σ S)

/-- A row is drawn from the current posterior, then k observations
are drawn from the experiment starting with the already paid addresses. -/
def trialLaw (state : σ) (paid : List Q) (ν : Law ι) (k : ℕ) : Law (Point ι R B k) where
  p w := ν.p w.1 * M.likelihood P x state paid w.1 (List.ofFn w.2)
  nonneg w := mul_nonneg (ν.nonneg _) (M.likelihood_nonneg _ _ _ _ _ _)
  total := by
    simp only [Point, Fintype.sum_prod_type, ← mul_sum, Machine.likelihood_total, mul_one, ν.total]

theorem trial_rows (state : σ) (paid : List Q) (ν : Law ι) (k : ℕ) :
    Projects ν (trialLaw P x M state paid ν k) Prod.fst := by
  intro f
  simp only [avg, trialLaw, Point, Fintype.sum_prod_type, ← sum_mul,
    ← mul_sum, Machine.likelihood_total, mul_one]

variable (π : Kernels.Law Ω ι) (z : σ)

def localTrial (a : Point ι R B T) (ht : t ≤ T) (ha : 0 < (M.law P π z T).p a)
    (k : ℕ) : Law (Point ι R B k) :=
  let s := M.finish z [] ((List.ofFn a.2).take t)
  trialLaw P π.sample M s.1 s.2 (M.atNode P π z a ht ha) k

theorem segment_same (u v : Stop (M.history P π z T)) (a : Point ι R B T)
    (hk : u.time a + k ≤ T)
    (hend : ∀ w, u.view w = u.view a → v.time w = u.time a + k) :
    SameAt u v a (fun w => segment hk w.2) := by
  intro x y hx hy hxa hya
  have h := M.sameAt P π z u v a k hend x y hx hy hxa hya
  rw [← h]
  dsimp only
  rw [← segment_list hk, ← segment_list hk]
  exact List.ofFn_injective.eq_iff.symm

/-- No suffix probability is postulated. The marginal law follows by
summing the full machine likelihood over cylinders of the next word. -/
theorem trial_projection (u : Stop (M.history P π z T)) (a : Point ι R B T)
    (ha : 0 < (M.law P π z T).p a) (hk : u.time a + k ≤ T) :
    Projects (localTrial P M π z a ((Nat.le_add_right _ _).trans hk) ha k)
      (startLaw u ha) (fun x => (x.1, segment hk x.2)) := by
  let cfg := M.finish z [] ((List.ofFn a.2).take (u.time a))
  have ht : u.time a ≤ T := (Nat.le_add_right _ _).trans hk
  let ν := M.atNode P π z a ht ha
  intro f
  calc
    _ = ∑ r : Word R B k, avg (startLaw u ha) (fun w =>
        if segment hk w.2 = r then f (w.1, r) else 0) := by
      rw [← avg_sum]
      simp
    _ = ∑ r : Word R B k, ∑ i, ν.p i *
        (M.likelihood P π.sample cfg.1 cfg.2 i (List.ofFn r) * f (i, r)) := by
      refine sum_congr rfl fun r _ => ?_
      have h := M.cylinder P π z a ht ha (List.ofFn r) (by simpa using hk)
        (fun i => f (i, r))
      dsimp only at h
      rw [List.length_ofFn] at h
      simp only [avg, startLaw, Stop.row, segment_eq hk]
      exact h
    _ = _ := by
      rw [sum_comm]
      simp only [avg, localTrial, trialLaw, Point, Fintype.sum_prod_type, mul_assoc, ν, cfg]

end
end SFM.InformationCost
