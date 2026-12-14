module
public import SFM.RecordGrowth

/-!
# A record for signed disagreements and changes to the retained event

Every step writes one slot. At a registered edge, a disagreement writes
the bit at the first endpoint. At a flag update, a removal writes a fixed
nondefault symbol. A public decision specifies the type of each slot.
All unused slots are empty. In particular the current word determines
every preceding word of a given length.
-/

@[expose] public section
namespace SFM.Information
open Finset Real Resample Movement Ticks
open scoped Classical
noncomputable section

variable {Ω T L ι : Type*}

def word (N : ℕ) (E : ℕ → Ω → Option Bool) (t : ℕ) (a : Ω) (j : Fin N) :=
  if j.val < t then E j.val a else none

theorem word_zero (N : ℕ) (E : ℕ → Ω → Option Bool) (a : Ω) :
    word N E 0 a = fun _ => none := by
  funext j
  simp [word]

theorem word_grows (N : ℕ) (E : ℕ → Ω → Option Bool) : Grows (word N E) := by
  intro i k hik
  refine ⟨fun r j => if j.val < i then r j else none, ?_⟩
  intro a
  funext j
  by_cases h : j.val < i
  · simp [word, h, h.trans_le hik]
  · simp [word, h]

variable [Fintype Ω] (H : History Ω T)

theorem word_appends (N : ℕ) (E : ℕ → Ω → Option Bool) :
    Appends H (word N E) E := by
  intro t a
  refine ⟨fun pair j => if j.val = t then pair.2 else pair.1 j, ?_⟩
  intro b _
  funext j
  by_cases h : j.val = t
  · simp [word, h]
  · have he : j.val < t+1 ↔ j.val < t := by omega
    simp [word, h, he]

/-- Slots for a single probability scale. At each non-observation update
of the record the transcript may be repeated, so that the next slot uses
the same posterior. A whole batch is thereby covered. -/
structure Journal (H : History Ω T) (X : L → Ω → Bool) (N : ℕ) (d : ℝ) where
  edge : ℕ → Ω → Option (L × L)
  known : ∀ t a b, H.info (t+1) a = H.info (t+1) b → edge t a = edge t b
  rare : ∀ t, t < N → ∀ a, 0 < H.μ.p a → ∀ i j, edge t a = some (i,j) →
    prob (kernel H.μ (H.info (t+1)) a) (fun b => X i b ≠ X j b) ≤ d
  erased : ℕ → Ω → Prop
  separate : ∀ t a, erased t a → edge t a = none

namespace Journal
variable {H} {X : L → Ω → Bool} {N : ℕ} {d : ℝ} (J : Journal H X N d)

def symbol (t : ℕ) (a : Ω) : Option Bool :=
  match J.edge t a with
  | none => if J.erased t a then some true else none
  | some (i,j) => if X i a ≠ X j a then some (X i a) else none

def logbook := word N J.symbol

def registrations (a : Ω) :=
  ∑ t ∈ range N, flag (fun b => J.edge t b ≠ none) a

def removals := ∑ t ∈ range N, prob H.μ.p (J.erased t)

theorem slot (t : ℕ) (ht : t < N) (a : Ω) (ha : 0 < H.μ.p a) :
    prob (kernel H.μ (H.info (t+1)) a) (fun b => J.symbol t b ≠ none) ≤
      d * flag (fun b => J.edge t b ≠ none) a +
      prob (kernel H.μ (H.info (t+1)) a) (J.erased t) := by
  let p := kernel H.μ (H.info (t+1)) a
  have hfix (b : Ω) (hb : 0 < p b) : J.edge t b = J.edge t a :=
    (J.known t a b (kernel_support H (t+1) a b hb)).symm
  cases he : J.edge t a with
  | none =>
    rw [flag, ite_eq_right (show ¬ J.edge t a ≠ none from not_not.mpr he), mul_zero, zero_add]
    apply le_of_eq
    unfold prob
    apply sum_congr rfl
    intro b _
    rcases (kernel_nonneg H.μ (H.info (t+1)) a b).eq_or_lt with hb | hb
    · rw [← hb, zero_mul, zero_mul]
    by_cases hx : J.erased t b <;> simp [flag, symbol, hfix b hb, he, hx]
  | some ij =>
    obtain ⟨i, j⟩ := ij
    rw [flag, ite_eq_left (show J.edge t a ≠ none by simp [he]), mul_one]
    refine le_trans ?_ (le_add_of_le_of_nonneg (J.rare t ht a ha i j he)
      (prob_nonneg (kernel_nonneg _ _ _) _))
    apply le_of_eq
    unfold prob
    apply sum_congr rfl
    intro b _
    rcases (kernel_nonneg H.μ (H.info (t+1)) a b).eq_or_lt with hb | hb
    · rw [← hb, zero_mul, zero_mul]
    by_cases hx : X i b = X j b <;> simp [flag, symbol, hfix b hb, he, hx]

theorem changed : changes H J.symbol none N ≤ d * avg H.μ J.registrations + J.removals := by
  have h (t : ℕ) (ht : t ∈ range N) := avg_mono H.μ (J.slot t (mem_range.mp ht))
  simp only [avg_add, avg_scale, avg_prob] at h
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum]
  have hh : (∑ t ∈ range N, avg H.μ (flag (fun b => J.edge t b ≠ none))) =
      avg H.μ J.registrations := by
    simp only [avg, registrations, mul_sum]
    rw [sum_comm]
  rw [hh]
  rfl

/-- An explicit form of the entropy estimate for one scale. The
probability of a change to the flag is charged only when it occurs. -/
theorem bound [Fintype ι] {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (u v : ι → Stop H) (hu : ∀ i a, (u i).time a ≤ (v i).time a)
    (hv : ∀ i a, (v i).time a ≤ N) (hd : Separate H u v) :
    ∑ i, avg H.μ (fun a => gain (frozen H J.logbook (u i))
      (kernel H.μ (u i).view a) (kernel H.μ (v i).view a)) ≤
    N * (2 * δ) + log (1/δ) * (d * avg H.μ J.registrations + J.removals) := by
  have h := growth_budget H J.logbook J.symbol none (word_appends H N J.symbol)
    hδ N (fun _ => none) (word_zero N J.symbol) (word_grows N J.symbol) u v hu hv hd
  have hl := log_nonneg ((one_le_div hδ).mpr hδ')
  refine h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left J.changed hl))
  norm_num

end Journal
end
end SFM.Information
