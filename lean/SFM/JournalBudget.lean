module
public import SFM.PaddedRecord
public import SFM.Crossing
public import SFM.StoppedHuber

/-!
# The augmented record estimate on any disjoint stopped comparisons

The assumptions concern the realized insertion rule and the allowed
erasure times. Each public registration sequence is a history of the
crossing graph. Each epoch supplies at most one erasure time on a path.
No independence between insertions, erasures, and observations is used.
-/

@[expose] public section
namespace SFM.Information
open Finset Real Resample Movement Ticks
open scoped Classical
noncomputable section

variable {Ω T L ι ε U : Type*} [Fintype Ω]
  {H : History Ω T} {X : L → Ω → Bool} {N : ℕ} {d : ℝ}

namespace Journal

variable (J : Journal H X N d)

/-- The most recent edge is first, as in Crossing.History. -/
def edges (a : Ω) : ℕ → List (L × L)
  | 0 => []
  | t+1 => (J.edge t a).toList ++ edges a t

theorem length_eq (a : Ω) (t : ℕ) :
    ((J.edges a t).length : ℝ) =
      ∑ k ∈ range t, flag (fun b => J.edge k b ≠ none) a := by
  induction t with
  | zero => simp [edges]
  | succ t ih =>
    rw [edges, List.length_append, Nat.cast_add, ih, sum_range_succ, add_comm]
    cases h : J.edge t a <;> simp [flag, h]

variable [Fintype ε] (erase : ε → Ω → Option ℕ)

/-- Each permitted time is attached to one epoch. The empty option means
the path ends without erasing that epoch's flag. -/
def erasureMass (H : History Ω T) (erase : ε → Ω → Option ℕ) :=
  ∑ e, prob H.μ.p (fun a => erase e a ≠ none)

theorem removals_le (hf : ∀ t, t < N → ∀ a, J.erased t a →
    ∃ e, erase e a = some t) :
    J.removals ≤ erasureMass H erase := by
  unfold removals erasureMass prob
  rw [sum_comm, sum_comm (s := (univ : Finset ε))]
  apply sum_le_sum
  intro a _
  rw [← mul_sum, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (H.μ.nonneg a)
  calc
    _ ≤ ∑ t ∈ range N, ∑ e, flag (fun b => erase e b = some t) a := by
      refine sum_le_sum fun t ht => ?_
      have hn : ∀ e, 0 ≤ flag (fun b => erase e b = some t) a :=
        fun e => by unfold flag; split <;> simp
      by_cases h : J.erased t a
      · obtain ⟨e, he⟩ := hf t (mem_range.mp ht) a h
        simpa only [flag, ite_eq_left h, ite_eq_left he] using
          single_le_sum (s := univ) (fun i _ => hn i) (mem_univ e)
      · simpa only [flag, ite_eq_right h] using sum_nonneg (s := univ) (fun i _ => hn i)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro e _
      cases h : erase e a with
      | none => simp [flag, h]
      | some t =>
        by_cases ht : t < N <;> simp [flag, h, ht]

variable [Fintype L]

def size (L : Type*) [Fintype L] : ℝ :=
  4 * Fintype.card L * Nat.log 2 (Fintype.card L)

theorem registration_bound
    (he : ∀ a, 0 < H.μ.p a → Crossing.History univ (J.edges a N)) :
    avg H.μ J.registrations ≤ size L := by
  rw [← avg_const H.μ (size L)]
  apply avg_mono H.μ
  intro a ha
  unfold registrations
  rw [← J.length_eq]
  have h := Crossing.insertion_bound (he a ha)
  rw [card_univ] at h
  unfold size
  exact_mod_cast h

theorem scaled_bound [Fintype ι] {δ r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : ∀ a, 0 < H.μ.p a → Crossing.History univ (J.edges a N))
    (hf : ∀ t, t < N → ∀ a, J.erased t a → r ≤ d ∧ ∃ e, erase e a = some t)
    (u v : ι → Stop H) (hu : ∀ i a, (u i).time a ≤ (v i).time a)
    (hv : ∀ i a, (v i).time a ≤ N) (hs : Separate H u v) :
    (∑ i, avg H.μ (fun a => gain (frozen H J.logbook (u i))
      (kernel H.μ (u i).view a) (kernel H.μ (v i).view a))) / d ≤
    (N * (2 * δ)) / d + log (1/δ) * (size L + erasureMass H erase / r) := by
  have hrm : J.removals / d ≤ erasureMass H erase / r := by
    have hn : 0 ≤ erasureMass H erase := sum_nonneg fun _ _ => prob_nonneg H.μ.nonneg _
    by_cases h : r ≤ d
    · exact (div_le_div_of_nonneg_right (J.removals_le erase
        (fun t ht a ha => (hf t ht a ha).2)) hd.le).trans
        (div_le_div_of_nonneg_left hn hr h)
    have hz : J.removals = 0 := by
      refine sum_eq_zero fun t ht => ?_
      have hc (a : Ω) : ¬J.erased t a := fun ha => h (hf t (mem_range.mp ht) a ha).1
      simp [prob, flag, hc]
    rw [hz, zero_div]
    exact div_nonneg hn hr.le
  refine (div_le_div_of_nonneg_right (J.bound hδ hδ' u v hu hv hs) hd.le).trans ?_
  rw [add_div, mul_div_assoc (log _), add_div, mul_div_cancel_left₀ _ hd.ne']
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (J.registration_bound he) hrm) (log_nonneg ((one_le_div hδ).mpr hδ')))



/-- At scale l the record at the earlier endpoint of each interval is
read at both endpoints. The quadratic term uses ordinary bit means. -/
def comparison [Fintype U] (d : U → ℝ) (J : ∀ l, Journal H X N (d l))
    (b n : ℝ) (u v : Stop H) (a : Ω) :=
  (∑ l, gain (frozen H (J l).logbook u) (kernel H.μ u.view a)
    (kernel H.μ v.view a) / d l) +
    toll b (means X (kernel H.μ v.view a)) (means X (kernel H.μ u.view a)) / n

/-- With a logarithmic number of scales, inverse-polynomial floors, and
polynomial N, the first sum has order polylog times the label count plus
the expected number of erased epochs divided by the rejection cap.
Choose δ with N δ below the smallest scale. -/
theorem combined [Fintype U] [Fintype ι] (d : U → ℝ) (J : ∀ l, Journal H X N (d l))
    {δ r n b : ℝ} (hd : ∀ l, 0 < d l) (hr : 0 < r) (hn : 0 < n)
    (hb : 0 < b) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : ∀ l a, 0 < H.μ.p a → Crossing.History univ ((J l).edges a N))
    (hf : ∀ l t, t < N → ∀ a, (J l).erased t a → r ≤ d l ∧ ∃ e, erase e a = some t)
    (u v : ι → Stop H) (hu : ∀ i a, (u i).time a ≤ (v i).time a)
    (hv : ∀ i a, (v i).time a ≤ N) (hs : Separate H u v) :
    ∑ i, avg H.μ (comparison d J b n (u i) (v i)) ≤
      (∑ l, ((N * (2 * δ)) / d l +
        log (1/δ) * (size L + erasureMass H erase / r))) + (Fintype.card L : ℝ)^2 / n := by
  unfold comparison
  simp only [avg_add, avg_sum, avg_div]
  rw [sum_add_distrib]
  apply add_le_add
  · rw [sum_comm]
    refine sum_le_sum fun l _ => ?_
    rw [← sum_div]
    exact (J l).scaled_bound erase (hd l) hr hδ hδ' (he l) (hf l) u v hu hv hs
  · rw [← sum_div]
    exact div_le_div_of_nonneg_right (StoppedHuber.disjoint_toll H u v N X hb hu hv hs) hn.le

end Journal
end
end SFM.Information
