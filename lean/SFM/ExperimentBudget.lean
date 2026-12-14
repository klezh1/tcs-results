module

public import SFM.JournalBudget

/-!
# Paying for tests chosen from the current transcript

At a positive start node the law of a proposed test is the posterior on
that node. Its recorded answers need only induce the same partition as
the end transcript within that node, on states of positive mass. This
permits a different test at each node. We compare its expected decrease
of the fixed-record potential with the comparison in the journal budget.

Use an interval for each possible launch time, empty if no test starts
there. The allowance is charged at the start and the whole test is
included in the analysis, even for the final budget-crossing test.
-/

@[expose] public section
namespace SFM.Information
open Finset Real Resample Movement Ticks
open scoped Classical
noncomputable section

variable {Ω T Y L ι U ε : Type*} [Fintype Ω] {H : History Ω T}
    {X : L → Ω → Bool} {N : ℕ}

/-- The posterior law at a reached start node. -/
def startLaw (u : Stop H) {a : Ω} (ha : 0 < H.μ.p a) : Law Ω :=
  ⟨kernel H.μ u.view a, kernel_nonneg _ _ _, kernel_total _ _ ha⟩

/-- The test may have different names for the answers and ignore all
inputs outside the current node. -/
def SameAt (u v : Stop H) (a : Ω) (trial : Ω → Y) : Prop :=
  ∀ x y, 0 < H.μ.p x → 0 < H.μ.p y → u.view x = u.view a → u.view y = u.view a →
    (trial x = trial y ↔ v.view x = v.view y)

private theorem start_support (u : Stop H) {a x : Ω}
    (hx : 0 < kernel H.μ u.view a x) : 0 < H.μ.p x ∧ u.view x = u.view a := by
  constructor
  · refine lt_of_le_of_ne (H.μ.nonneg x) fun e => hx.ne' ?_
    simp [kernel, ← e]
  · by_contra h
    simp [kernel, h] at hx

/-- Conditioning first at the current node, then on the chosen test,
gives the actual terminal posterior. -/
theorem kernel_at_start (u v : Stop H) (hu : ∀ a, u.time a ≤ v.time a)
    {a : Ω} (ha : 0 < H.μ.p a) (trial : Ω → Y) (he : SameAt u v a trial)
    {x : Ω} (hx : 0 < kernel H.μ u.view a x) :
    kernel (startLaw u ha) trial x = kernel H.μ v.view x := by
  obtain ⟨hx', hxa⟩ := start_support u hx
  have hrow (y : Ω) :
      (if trial y = trial x then (startLaw u ha).p y else 0) =
      (if v.view y = v.view x then H.μ.p y else 0) / mass H.μ u.view a := by
    rcases (H.μ.nonneg y).eq_or_lt with hy | hy
    · simp [startLaw, kernel, ← hy]
    by_cases hya : u.view y = u.view a
    · rw [he y x hy hx' hya hxa]
      by_cases hyx : v.view y = v.view x <;> simp [hyx, startLaw, kernel, hya]
    · have hne : v.view y ≠ v.view x :=
        fun e => hya ((u.refine v hu y x e).trans hxa)
      simp [startLaw, kernel, hya, hne]
  have hm : mass (startLaw u ha) trial x =
      mass H.μ v.view x / mass H.μ u.view a := by
    rw [mass, mass, sum_filter, sum_filter, sum_div]
    apply sum_congr rfl
    intro y _
    by_cases hy : v.view y = v.view x <;> simpa only [hy, ↓reduceIte] using hrow y
  funext y
  have hd := congrArg (· / (mass H.μ v.view x / mass H.μ u.view a)) (hrow y)
  rw [div_div_div_cancel_right₀ (mass_pos H.μ u.view ha).ne'] at hd
  by_cases hy : v.view y = v.view x <;> by_cases ht : trial y = trial x <;>
    simp only [kernel, hm, hy, ht, ↓reduceIte, zero_div] at hd ⊢ <;> exact hd

/-- Index possible test launches by the time immediately before the test. -/
def launch (H : History Ω T) (i : Fin N) : Stop H :=
  ⟨fun _ => i.val, fun _ _ _ _ _ => rfl⟩

/-- A time with no launch has end time equal to start time. Each actual
launch waits for all earlier launches on its path to finish. -/
theorem separate_launch (v : Fin N → Stop H)
    (hwait : ∀ i j : Fin N, i < j → ∀ a, j.val < (v j).time a → (v i).time a ≤ j.val) :
    Separate H (launch H) v := by
  intro t a i j hi hj
  change i.val ≤ t ∧ t < (v i).time a at hi
  change j.val ≤ t ∧ t < (v j).time a at hj
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hi.2.not_ge ((hwait i j h a (hj.1.trans_lt hj.2)).trans hj.1))
  · exact h
  · exact False.elim (hj.2.not_ge ((hwait j i h a (hi.1.trans_lt hi.2)).trans hi.1))

namespace Journal

variable [Fintype L] [Fintype U] (d : U → ℝ) (J : ∀ l, Journal H X N (d l))

/-- All words are frozen at launch. On the launch fiber this time
is constant even if it is different elsewhere in the tree. -/
def startRecords (hd : ∀ l, 0 < d l) (u : Stop H) :
    Records Ω U (fun _ => Fin N → Option Bool) :=
  ⟨fun l => frozen H (J l).logbook u, d, hd⟩

omit [Fintype L] [Fintype U] in
theorem startRecords_at (hd : ∀ l, 0 < d l) (u : Stop H) (l : U)
    {a x : Ω} (hx : 0 < kernel H.μ u.view a x) :
    (startRecords d J hd u).record l x = (J l).logbook (u.time a) x := by
  have ht := congrArg Prod.fst (start_support u hx).2
  change u.time x = u.time a at ht
  simp only [startRecords, frozen, ht]

/-- Expected value of the nonnegative journal comparison, conditional on
the launch history, under the ordinary posterior. -/
def nodeDrop (b n : ℝ) (u v : Stop H) (a : Ω) : ℝ :=
  posterior H.μ u.view (comparison d J b n u v) a

/-- Compute profitability inside one node using only the chosen test.
In particular there is no conditioning on later success events. -/
theorem nodeDrop_eq (hd : ∀ l, 0 < d l) (b n : ℝ) (u v : Stop H)
    (hu : ∀ a, u.time a ≤ v.time a) {a : Ω} (ha : 0 < H.μ.p a)
    (trial : Ω → Y) (he : SameAt u v a trial) :
    nodeDrop d J b n u v a =
      energy X (startRecords d J hd u) b n (startLaw u ha).p -
      avg (startLaw u ha) (fun x => energy X (startRecords d J hd u) b n
        (kernel (startLaw u ha) trial x)) := by
  rw [← mean_charge]
  unfold nodeDrop posterior avg
  apply sum_congr rfl
  intro x _
  change kernel H.μ u.view a x * _ = kernel H.μ u.view a x * _
  rcases (kernel_nonneg H.μ u.view a x).eq_or_lt with hx | hx
  · rw [← hx, zero_mul, zero_mul]
  have ha' := fiber_eq H.μ u.view (start_support u hx).2
  simp only [comparison, ha', charge, spent, cost, kernel_at_start u v hu ha trial he hx]
  rfl

theorem nodeDrop_nonneg (hd : ∀ l, 0 < d l) {b n : ℝ} (hb : 0 < b) (hn : 0 < n)
    (u v : Stop H) (hu : ∀ a, u.time a ≤ v.time a) {a : Ω} (ha : 0 < H.μ.p a) :
    0 ≤ nodeDrop d J b n u v a := by
  rw [nodeDrop_eq d J hd b n u v hu ha v.view (fun _ _ _ _ _ _ => Iff.rfl), ← mean_charge]
  exact avg_nonneg _ (charge_nonneg _ _ _ _ hb hn)

theorem mean_nodeDrop (b n : ℝ) (u v : Stop H) :
    avg H.μ (nodeDrop d J b n u v) = avg H.μ (comparison d J b n u v) :=
  mean_posterior H.μ u.view _

variable [Fintype ι]

/-- Use the allowance of the single selected test at each start. A
zero allowance imposes no gain hypothesis. No decision on any other
node is constrained by the choice at this one. -/
theorem pay_at_rate (hd : ∀ l, 0 < d l) {b n rate : ℝ} (hb : 0 < b) (hn : 0 < n)
    (hrate : 0 < rate) (u v : ι → Stop H)
    (hu : ∀ i a, (u i).time a ≤ (v i).time a)
    (Q : ι → Ω → ℝ) (hp : ∀ i a, 0 < H.μ.p a → 0 < Q i a →
      rate * Q i a ≤ nodeDrop d J b n (u i) (v i) a) :
    rate * avg H.μ (fun a => ∑ i, Q i a) ≤
      ∑ i, avg H.μ (comparison d J b n (u i) (v i)) := by
  rw [avg_sum, mul_sum]
  apply sum_le_sum
  intro i _
  rw [← avg_scale, ← mean_nodeDrop]
  refine avg_mono H.μ fun a ha => ?_
  rcases le_or_gt (Q i a) 0 with hq | hq
  · exact (mul_nonpos_of_nonneg_of_nonpos hrate.le hq).trans
      (nodeDrop_nonneg d J hd hb hn (u i) (v i) (hu i) ha)
  · exact hp i a ha hq

/-- The expected sum of all charged allowances is at most the full
information budget divided by the profitability threshold per call. -/
theorem payment [Fintype ε] (erase : ε → Ω → Option ℕ)
    {δ r n b rate : ℝ} (hd : ∀ l, 0 < d l) (hr : 0 < r) (hn : 0 < n)
    (hb : 0 < b) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : ∀ l a, 0 < H.μ.p a → Crossing.History univ ((J l).edges a N))
    (hf : ∀ l t, t < N → ∀ a, (J l).erased t a → r ≤ d l ∧ ∃ e, erase e a = some t)
    (u v : ι → Stop H) (hu : ∀ i a, (u i).time a ≤ (v i).time a)
    (hv : ∀ i a, (v i).time a ≤ N) (hs : Separate H u v)
    (hrate : 0 < rate) (Q : ι → Ω → ℝ)
    (hp : ∀ i a, 0 < H.μ.p a → 0 < Q i a →
      rate * Q i a ≤ nodeDrop d J b n (u i) (v i) a) :
    avg H.μ (fun a => ∑ i, Q i a) ≤
      ((∑ l, ((N * (2 * δ)) / d l +
        log (1/δ) * (size L + erasureMass H erase / r))) + (Fintype.card L : ℝ)^2 / n) /
        rate := by
  rw [le_div_iff₀ hrate, mul_comm]
  exact (pay_at_rate d J hd hb hn hrate u v hu Q hp).trans
    (combined erase d J hd hr hn hb hδ hδ' he hf u v hu hv hs)

end Journal
end
end SFM.Information
