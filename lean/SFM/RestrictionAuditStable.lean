module

public import SFM.RestrictionAuditEpoch

/-!
# Stability for all birth pairs

The algorithm applies separation to current representatives. The clocks
use every birth label, even one no longer present in the restricted
optimization problem. The two views have identical retained measurements
on positive rows. No restriction is imposed on zero-weight rows.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Epoch

open Finset Movement
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} {g : Ground n} (E : Epoch g ι) (X : ι → Finset (Fin n))
  [Fintype ι] (μ : Resample.Law ι) {w : ι → ℝ}

theorem joint_leaders (hv : E.Valid X w) (hs : ∀ a, 0 < μ.p a → 0 < w a)
    (i j : Index g.size) :
    E.joint X μ i j = E.joint X μ (E.live.leader i) (E.live.leader j) := by
  rw [joint, joint, gap_eq, gap_eq, prob, prob]
  refine sum_congr rfl fun a _ => ?_
  by_cases hp : 0 < μ.p a
  · by_cases he : E.keep a
    · have ha := hv a (hs a hp) he
      by_cases hd : bit (birth g X a) (E.live.leader i) = bit (birth g X a) (E.live.leader j) <;>
        simp [flag, bits, E.live.bit_leader ha i, E.live.bit_leader ha j, hd]
    · simp [flag, he]
  · simp [le_antisymm (not_lt.mp hp) (μ.nonneg a)]

theorem joint_zero (hv : E.Valid X w) (hs : ∀ a, 0 < μ.p a → 0 < w a)
    {i j : Index g.size} (h : E.live.leader i = E.live.leader j) :
    E.joint X μ i j = 0 := by
  rw [E.joint_leaders X μ hv hs, h, joint, gap_eq]
  simp [prob, flag]

theorem distance_floor (hv : E.Valid X w) (hs : ∀ a, 0 < μ.p a → 0 < w a)
    {s : Budget.Scale} (h : E.Stable X μ s) {i j : Index g.size}
    (he : E.live.leader i ≠ E.live.leader j) :
    s.p (-32000064) ≤ E.distance X μ i j := by
  rw [distance, E.joint_leaders X μ hv hs]
  exact h _ _ (mt E.live.leader_eq_iff.mpr he)

theorem joint_floor (hv : E.Valid X w) (hs : ∀ a, 0 < μ.p a → 0 < w a)
    {s : Budget.Scale} (ha : E.admitted μ s) (h : E.Stable X μ s) {i j : Index g.size}
    (hp : 0 < E.joint X μ i j) :
    s.p (-32000064) / 2 ≤ E.joint X μ i j := by
  have he : E.live.leader i ≠ E.live.leader j :=
    fun h => hp.ne' (E.joint_zero X μ hv hs h)
  have ht := (le_div_iff₀ (E.retained_pos μ s ha)).mp (E.distance_floor X μ hv hs h he)
  linarith only [ht, mul_le_mul_of_nonneg_left (E.retained_half μ s ha) (s.nn (-32000064))]

theorem joint_zero_iff (hv : E.Valid X w) (hs : ∀ a, 0 < μ.p a → 0 < w a)
    {s : Budget.Scale} (h : E.Stable X μ s) {i j : Index g.size} :
    E.joint X μ i j = 0 ↔ E.live.leader i = E.live.leader j := by
  refine ⟨fun hz => ?_, E.joint_zero X μ hv hs⟩
  by_contra he
  have hd := E.distance_floor X μ hv hs h he
  rw [distance, hz, zero_div] at hd
  exact (s.positive _).not_ge hd

/-- The cover needs to contain at least one end of each pair with zero
joint weight. This suffices for a pathwise bound on the number of
mergers, also just before a rejection. -/
theorem merge_count (hv : E.Valid X w) (hs : ∀ a, 0 < μ.p a → 0 < w a)
    {A : Finset (Index g.size)}
    (h : ∀ i j, i ≠ j → E.joint X μ i j = 0 → i ∈ A ∨ j ∈ A) :
    g.size ≤ E.live.size + A.card :=
  E.live.count fun i j hn he => h i j hn (E.joint_zero X μ hv hs he)

theorem birth_distance (i j : Index g.size) :
    RestrictionAudit.distance μ (birth g X) i j =
      RestrictionAudit.distance μ X (g.origin i) (g.origin j) := by
  simp only [RestrictionAudit.distance, birth_bit]

theorem start_floor {s : Budget.Scale}
    (h : g.Separated (RestrictionAudit.distance μ X) (s.p (-32000032))) :
    (start g ι).Stable X μ s := by
  intro (i : Index g.size) (j : Index g.size) hij
  have he := h i j hij
  rw [← birth_distance (g := g) X μ i j] at he
  have ho (l : Index g.size) : (start g ι).live.origin l = l := by
    cases l <;> rfl
  rw [ho, ho]
  change s.p (-32000064) ≤ gap (fun _ => True) (bits (birth g X) i)
    (bits (birth g X) j) μ.p / prob μ.p (fun _ => True)
  rw [distance_eq] at he
  have ht : prob μ.p (fun _ => True) = 1 := by simpa [prob, flag] using μ.total
  rw [ht, div_one]
  exact (s.mono (by decide : (-32000064 : ℤ) ≤ -32000032)).trans he

end
end SFM.RestrictionAudit.Epoch
