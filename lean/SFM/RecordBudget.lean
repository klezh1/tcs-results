module

public import SFM.Information

/-!
# Total information charged to changing records

A growing record retains its old projections. The endpoints of a
comparison may be selected by the transcript. Intervals need only be
disjoint on each path, and their number can be padded by empty ones.
Each comparison sees the starting record, held fixed until its end.
-/

@[expose] public section
namespace SFM.Information
open Finset Real Resample Movement Ticks RecordEntropy
open scoped Classical
noncomputable section

variable {Ω T Y ι : Type*} [Fintype Ω] (H : History Ω T)

/-- The record has fixed finite capacity. Positions that will only be
used later may be filled with any publicly specified default. -/
def Grows (R : ℕ → Ω → Y) : Prop :=
  ∀ i j, i ≤ j → ∃ π : Y → Y, ∀ a, π (R j a) = R i a

def frozen (R : ℕ → Ω → Y) (u : Stop H) (a : Ω) := R (u.time a) a

theorem kernel_support (t : ℕ) (a b : Ω) (h : 0 < kernel H.μ (H.info t) a b) :
    H.info t a = H.info t b := by
  by_contra he
  simp [kernel, Ne.symm he] at h

theorem follows (t : ℕ) (a b : Ω) (h : kernel H.μ (H.info t) a b = 0) :
    kernel H.μ (H.info (t+1)) a b = 0 := by
  by_cases he : H.info (t+1) b = H.info (t+1) a
  · rw [kernel, ite_eq_left (H.refines _ _ _ he)] at h
    rcases (H.μ.nonneg b).eq_or_lt with hb | hb
    · simp [kernel, ← hb]
    have hm : 0 < mass H.μ (H.info t) a := by
      simp only [mass, ← H.refines _ _ _ he]
      exact mass_pos H.μ (H.info t) hb
    exact absurd h (div_pos hb hm).ne'
  · simp [kernel, he]

variable [Fintype Y] (R : ℕ → Ω → Y)

def step (t : ℕ) (a : Ω) :=
  gain (R t) (kernel H.μ (H.info t) a) (kernel H.μ (H.info (t+1)) a)

def stored (t : ℕ) :=
  avg H.μ (fun a => entropy (R t) (kernel H.μ (H.info t) a))

def inserted (t : ℕ) :=
  avg H.μ (fun a => entropy (R (t+1)) (kernel H.μ (H.info (t+1)) a) -
    entropy (R t) (kernel H.μ (H.info (t+1)) a))

theorem stored_nonneg (t : ℕ) : 0 ≤ stored H R t := by
  rw [← avg_const H.μ 0]
  exact avg_mono H.μ fun a ha => entropy_nonneg (R t)
    (kernel_nonneg H.μ (H.info t) a) (kernel_total H.μ (H.info t) ha)

theorem step_nonneg (t : ℕ) (a : Ω) : 0 ≤ step H R t a :=
  charge_nonneg _ (kernel_nonneg _ _ _) (kernel_nonneg _ _ _) (follows H t a)

/-- One revelation followed by new entries. The order of the two charges
is crucial when the new entries depend on what is revealed. -/
theorem accounting (N : ℕ) :
    ∑ t ∈ range N, avg H.μ (step H R t) =
      stored H R 0 + ∑ t ∈ range N, inserted H R t - stored H R N := by
  have eq (t : ℕ) : avg H.μ (step H R t) =
      stored H R t + inserted H R t - stored H R (t+1) := by
    unfold step stored inserted
    rw [mean_gain H.μ _ _ (R t) (H.refines t), avg_sub]
    ring
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, eq n]
    ring

theorem prefix_le (hg : Grows R) (u : Stop H) (t : ℕ) (a : Ω) (ha : u.time a ≤ t) :
    gain (frozen H R u) (kernel H.μ (H.info t) a) (kernel H.μ (H.info (t+1)) a)
      ≤ step H R t a := by
  obtain ⟨π, hπ⟩ := hg _ _ ha
  refine charge_mono _ _ π ?_ (kernel_nonneg _ _ _) (kernel_nonneg _ _ _) (follows H t a)
  intro b hb
  rw [frozen, ← u.known _ a b (kernel_support H t a b hb) ha]
  exact hπ b

variable (u v : ι → Stop H)

/-- Disjointness is only required for transitions, never for endpoints. -/
def Separate : Prop :=
  ∀ t a i j, (u i).active (v i) t a → (u j).active (v j) t a → i = j

variable [Fintype ι]

theorem at_most_once (hg : Grows R) (hd : Separate H u v) (t : ℕ) (a : Ω) :
    ∑ i, flag ((u i).active (v i) t) a *
      gain (frozen H R (u i)) (kernel H.μ (H.info t) a) (kernel H.μ (H.info (t+1)) a)
        ≤ step H R t a := by
  by_cases h : ∃ i, (u i).active (v i) t a
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · rw [flag, ite_eq_left hi, one_mul]
      exact prefix_le H R hg (u i) t a hi.1
    intro j _ hji
    have hj : ¬ (u j).active (v j) t a := fun h => hji (hd t a j i h hi)
    simp [flag, hj]
  · push Not at h
    simpa [flag, h] using step_nonneg H R t a

theorem disjoint_budget (N : ℕ) (hg : Grows R)
    (hu : ∀ i a, (u i).time a ≤ (v i).time a)
    (hv : ∀ i a, (v i).time a ≤ N) (hd : Separate H u v) :
    ∑ i, avg H.μ (fun a => gain (frozen H R (u i))
      (kernel H.μ (u i).view a) (kernel H.μ (v i).view a)) ≤
    stored H R 0 + ∑ t ∈ range N, inserted H R t := by
  calc
    _ ≤ ∑ t ∈ range N, avg H.μ (step H R t) := by
      simp_rw [Stop.split _ _ N _ (hu _) (hv _)]
      rw [sum_comm]
      refine sum_le_sum fun t _ => ?_
      have h : ∀ f : ι → Ω → ℝ, ∑ i, avg H.μ (f i) = avg H.μ (fun a => ∑ i, f i a) := by
        intro f
        simp only [avg, mul_sum]
        rw [sum_comm]
      rw [h]
      exact avg_mono H.μ fun a _ => at_most_once H R u v hg hd t a
    _ ≤ _ := by rw [accounting]; exact sub_le_self _ (stored_nonneg H R N)

end
end SFM.Information
