module

public import SFM.PriceTransportExpectation

/-!
# Repeated calibration with a random inner experiment

The public phase need not determine all measurements. Each trial may
sample and install additional records before measuring the total.
The retained ticket certifies every winning record on all later
extensions, and the probability of missing a target is exactly the
corresponding power of the single-trial probability.
-/

@[expose] public section
namespace SFM.PriceTransport.Repeat
open Finset MeasuredSample SlabSlack Selection
open scoped Classical
noncomputable section

variable {α Y : Type} (v : Goal α Y) (c : Y → Table α → ℝ)

def run : ℕ → Y → Goal α Y
  | 0, y, _, g => g y
  | n+1, y, f, g => v f fun z =>
      run n (if c z f ≤ c y f then z else y) f g

def best (n : ℕ) : Goal α Y :=
  fun f g => v f fun y => run v c n y f g

variable {v} {E : Y → Prop} {f : Table α} (hv : Expectation (v f) E)

include hv

theorem bad_run (n : ℕ) (y : Y) (x : ℝ) :
    run v c n y f (bad c f x) = v f (bad c f x) ^ n * bad c f x y := by
  induction n generalizing y with
  | zero => simp [run]
  | succ n ih =>
    have he (z : Y) : bad c f x (if c z f ≤ c y f then z else y) =
        bad c f x z * bad c f x y := by
      unfold bad
      split_ifs <;> first | ring1 | linarith
    rw [run,pow_succ]
    simp_rw [ih,he, mul_comm (bad c f x _) (bad c f x y)]
    rw [hv.scale,hv.scale]
    ring

theorem bad_best (n : ℕ) (x : ℝ) :
    best v c n f (bad c f x) = v f (bad c f x) ^ (n+1) := by
  rw [best,pow_succ]
  simp_rw [bad_run c hv]
  exact hv.scale _ _

theorem tail (n : ℕ) {x : ℝ} (hx : v f (bad c f x) ≤ 1/2) :
    best v c n f (bad c f x) ≤ (1/2)^(n+1) := by
  rw [bad_best c hv]
  exact pow_le_pow_left₀ (hv.nonneg (fun _ _ => by unfold bad; split <;> simp)) hx _

theorem union_run (n : ℕ) (y : Y) {g : Y → ℝ} (hg : ∀ y, 0 ≤ g y) :
    run v c n y f g ≤ n * v f g + g y := by
  induction n generalizing y with
  | zero => simp [run]
  | succ n ih =>
    rw [run]
    calc
      _ ≤ v f (fun z => n * v f g + (g z + g y)) := by
        refine hv.mono fun z _ => (ih _).trans (add_le_add le_rfl ?_)
        split
        · exact le_add_of_nonneg_right (hg _)
        · exact le_add_of_nonneg_left (hg _)
      _ = _ := by rw [hv.add,hv.const,hv.add,hv.const,Nat.cast_succ]; ring

theorem union_best (n : ℕ) {g : Y → ℝ} (hg : ∀ y, 0 ≤ g y) :
    best v c n f g ≤ ((n : ℝ)+1) * v f g := by
  refine (hv.mono (g := fun y => run v c n y f g) (k := fun y => n * v f g + g y)
    (fun y _ => union_run c hv n y hg)).trans_eq ?_
  rw [hv.add,hv.const]
  ring

omit hv

variable [Fintype α] [DecidableEq α] {h : History α} {q b : ℕ}
    {R : History α → Y → Prop} (ht : Timed h q b (Ticket R) v)
    (hc : ∀ l y, R l y → Measured l (c y))

include ht hc

theorem timed_run (n : ℕ) {l : History α} (hl : h ⊆ l)
    (y : Y) (hy : (Ticket R).paid l y) :
    Timed l (n*q) (n*b) (Ticket R) (run v c n y) := by
  induction n generalizing l y with
  | zero => exact Ticket.fixed hy
  | succ n ih =>
    rw [Nat.succ_mul, Nat.succ_mul, Nat.add_comm _ q, Nat.add_comm _ b]
    refine Ticket.post (ht.extend hl)
      (k := fun z f g => run v c n (if c z f ≤ c y f then z else y) f g) ?_
    intro t he z hz
    have h' : h ⊆ t := fun {_} hu => he (hl hu)
    have hp := (hc t z (Ticket.get hz)).le (hc t y (hy t he))
    refine (Timed.branch hp (ih h' z hz) (ih h' y (Ticket.extend hy he))).congr ?_
    intro x _ g
    split <;> rename_i ht' <;> simp [ht']

theorem timed (n : ℕ) :
    Timed h ((n+1)*q) ((n+1)*b) (Ticket R) (best v c n) := by
  rw [Nat.succ_mul, Nat.succ_mul, Nat.add_comm _ q, Nat.add_comm _ b]
  exact Ticket.post ht (k := run v c n) (fun _ hl => timed_run c ht hc n hl)

end
end SFM.PriceTransport.Repeat
