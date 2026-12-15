module

public import SFM.PriceTransportPaid

/-!
# Compiling best-of-many calibration

Every trial consists of independent public coins and one predetermined
list of queries. The winner is selected using paid signs. A continuation
may reuse all addresses of the winning trial at no extra charge.
-/

@[expose] public section
namespace SFM.PriceTransport.Selection

open Finset SlabSlack MeasuredSample
open scoped Classical
noncomputable section

variable {J α β : Type} (μ : SlabSlack.Law J) (c : J → Table α → ℝ)

def run : ℕ → J → Goal α J
  | 0, a, _, g => g a
  | n+1, a, f, g => (Choice.rounded μ).mean fun b =>
      run n (if c b f ≤ c a f then b else a) f g

/-- The total number of trials is one plus n. -/
def best (n : ℕ) : Goal α J :=
  fun f g => (Choice.rounded μ).mean fun a => run μ c n a f g

theorem run_congr {f : Table α} {g k : J → ℝ}
    (he : ∀ j ∈ μ.support, g j = k j) (n : ℕ) (a : J) (ha : a ∈ μ.support) :
    run μ c n a f g = run μ c n a f k := by
  induction n generalizing a with
  | zero => exact he a ha
  | succ n ih =>
    rw [run,run]
    refine sum_congr rfl fun b hb => congrArg ((Choice.rounded μ).prob b * ·) (ih _ ?_)
    split
    · exact hb
    · exact ha

theorem best_congr {f : Table α} {g k : J → ℝ}
    (he : ∀ j ∈ μ.support, g j = k j) (n : ℕ) :
    best μ c n f g = best μ c n f k :=
  sum_congr rfl fun a ha => congrArg ((Choice.rounded μ).prob a * ·) (run_congr μ c he n a ha)

def bad (f : Table α) (x : ℝ) (a : J) : ℝ := if x < c a f then 1 else 0

theorem bad_run (n : ℕ) (a : J) (f : Table α) (x : ℝ) :
    run μ c n a f (bad c f x) =
      (Choice.rounded μ).mean (bad c f x) ^ n * bad c f x a := by
  induction n generalizing a with
  | zero => simp [run]
  | succ n ih =>
    rw [run, pow_succ, mul_assoc, Law.mean, Law.mean, sum_mul, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [ih]
    have he : bad c f x (if c b f ≤ c a f then b else a) = bad c f x b * bad c f x a := by
      unfold bad
      split_ifs <;> first | ring1 | linarith
    rw [he]
    unfold Law.mean
    ring

theorem bad_best (n : ℕ) (f : Table α) (x : ℝ) :
    best μ c n f (bad c f x) = (Choice.rounded μ).mean (bad c f x) ^ (n+1) := by
  rw [best, pow_succ]
  simp_rw [bad_run]
  unfold Law.mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The zero-diameter case is included. -/
theorem markov {ν : SlabSlack.Law J} (g : J → ℝ)
    (hn : ∀ j ∈ ν.support, 0 ≤ g j) {x : ℝ} (he : ν.mean g ≤ x) :
    ν.mean (fun j => if 2*x < g j then 1 else 0) ≤ 1/2 := by
  have hm : 0 ≤ ν.mean g := sum_nonneg fun j hj => mul_nonneg (ν.nonneg j hj) (hn j hj)
  rcases (hm.trans he).eq_or_lt with hz | hp
  · have h0 : ν.mean g = 0 := le_antisymm (he.trans hz.ge) hm
    have hw : ∀ j ∈ ν.support, ν.prob j * g j = 0 :=
      (sum_eq_zero_iff_of_nonneg
        (fun j hj => mul_nonneg (ν.nonneg j hj) (hn j hj))).mp h0
    have hzero : ν.mean (fun j => if 2*x < g j then 1 else 0) = 0 := by
      apply sum_eq_zero
      intro j hj
      dsimp only
      split
      · next h =>
        have hpos : 0 < g j := by linarith
        rw [(mul_eq_zero.mp (hw j hj)).resolve_right hpos.ne', zero_mul]
      · exact mul_zero _
    rw [hzero]
    norm_num
  · apply (mul_le_mul_iff_right₀ (show 0 < 2*x by positivity)).mp
    rw [show 2*x*(1/2) = x by ring]
    refine le_trans ?_ he
    unfold Law.mean
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (ν.nonneg j hj)
    dsimp only
    split
    · next h => rw [mul_one]; exact h.le
    · rw [mul_zero]; exact hn j hj

theorem tail (n : ℕ) (f : Table α)
    (hn : ∀ j ∈ μ.support, 0 ≤ c j f) {x : ℝ} (he : μ.mean (fun j => c j f) ≤ x) :
    best μ c n f (bad c f (4*x)) ≤ (1/2) ^ (n+1) := by
  rw [bad_best]
  apply pow_le_pow_left₀
  · exact sum_nonneg fun j hj => mul_nonneg ((Choice.rounded μ).nonneg j hj)
      (by unfold bad; split <;> simp)
  · rw [show 4*x = 2*(2*x) by ring]
    exact markov (ν := Choice.rounded μ) (fun j => c j f) hn
      ((Choice.rounded_mean μ hn).trans (mul_le_mul_of_nonneg_left he (by norm_num)))

variable [Fintype α] [DecidableEq α] (reads : J → History α) {h : History α}
    {D : Decoder α β} {q d : ℕ} (v : J → Goal α β)
    (hm : ∀ j ∈ μ.support, Measured (reads j) (c j))
    (hd : ∀ j ∈ μ.support, (reads j).length = d)
    (hv : ∀ j ∈ μ.support, ∀ l : History α, h ⊆ l → reads j ⊆ l → Compiles l q D (v j))

include hm hd hv

theorem compile_run (n : ℕ) (a : J) (ha : a ∈ μ.support)
    (l : History α) (hl : h ⊆ l) (hr : reads a ⊆ l) :
    Compiles l (q + n*d) D (fun f g => run μ c n a f (fun j => v j f g)) := by
  induction n generalizing a l with
  | zero =>
    rw [zero_mul, Nat.add_zero]
    exact hv a ha l hl hr
  | succ n ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    refine Choice.compile_rounded' μ (v := fun b f g =>
      run μ c n (if c b f ≤ c a f then b else a) f (fun j => v j f g)) ?_
    intro b hb
    rw [← hd b hb]
    refine read_list (reads b) ?_
    rw [hd b hb]
    have hl' : h ⊆ reads b ++ l := fun {_} hq => List.mem_append.mpr (Or.inr (hl hq))
    have hr' : reads a ⊆ reads b ++ l := fun {_} hq => List.mem_append.mpr (Or.inr (hr hq))
    have hb' := List.subset_append_left (reads b) l
    have hp := ((hm b hb).mono hb').le ((hm a ha).mono hr')
    refine (Compiles.branch hp (ih b hb _ hl' hb') (ih a ha _ hl' hr')).congr ?_
    intro f _ g
    split <;> rfl

theorem compile (n : ℕ) :
    Compiles h (q + (n+1)*d) D (fun f g => best μ c n f (fun j => v j f g)) := by
  rw [Nat.succ_mul, ← Nat.add_assoc]
  refine Choice.compile_rounded' μ (v := fun a f g => run μ c n a f (fun j => v j f g)) ?_
  intro a ha
  rw [← hd a ha]
  refine read_list (reads a) ?_
  apply (compile_run μ c reads v hm hd hv n a ha _ (List.subset_append_right _ _)
    (List.subset_append_left _ _)).mono
  rw [hd a ha]

end
end SFM.PriceTransport.Selection
