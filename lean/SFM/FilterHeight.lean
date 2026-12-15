module

public import SFM.FilterControl

/-!
# Polynomial fuel for arbitrarily interleaved mergers and sweeps

A change of representatives can invalidate preparedness and resets
the inner budget. The first sweep after a reset pays one extra step.
At a fixed ordinary posterior every continuing step strictly reduces
the resulting rank, including the first sweep from any graph store.
-/

@[expose] public section
namespace SFM.FilterSweep.Control
open Finset Movement Resample Budget RestrictionAudit
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {g : Ground n}
    (Y : ι → Finset (Fin n)) (s : Scale) (ν : Law ι)
    (E : Epoch g ι) (P : Store (Index n) n)

def remainder := if Prepared (bits Y) s ν E.keep P then rank P else steps (Index n) n - 1

def height := E.live.size * steps (Index n) n + remainder Y s ν E P

theorem below : remainder Y s ν E P < steps (Index n) n := by
  have hh := rank_bound P
  unfold remainder
  split <;> omega

theorem height_lt : height Y s ν E P < (E.live.size + 1) * steps (Index n) n := by
  rw [height, Nat.add_mul, one_mul]
  exact Nat.add_lt_add_left (below Y s ν E P) _

theorem height_le (hn : 2 ≤ n) : height Y s ν E P < n^15 := by
  have hc : Fintype.card (Index n) ≤ 2*n := by simp [Index]; omega
  have hm : E.live.size + 1 ≤ n^2 := by
    have hl := E.live.size_le.trans g.size_le
    nlinarith
  exact (height_lt Y s ν E P).trans_le
    ((Nat.mul_le_mul hm (steps_le _ hn hc)).trans_eq (by rw [← pow_add]))

variable {Y s ν E P} {μ : Law ι}

theorem after_update (he : (filtered Y s μ ν E P).keep ≠ E.keep) :
    remainder Y s ν (filtered Y s μ ν E P) (graph Y μ ν E P) < remainder Y s ν E P := by
  have hh : Prepared (bits Y) s ν (filtered Y s μ ν E P).keep (graph Y μ ν E P) :=
    prepared _ _ _ _ (FilterSweep.sweep (bits Y) ν E.keep μ P)
  rw [remainder, ite_eq_left hh, remainder]
  split
  · next h => exact decreases h (FilterSweep.sweep (bits Y) ν E.keep μ P) he
  · have h := rank_bound (graph Y μ ν E P)
    omega

theorem Tick.decrease (K : Tick Y s μ ν E P) (h : K.continues) :
    height Y s ν K.epoch K.store < height Y s ν E P := by
  cases K with
  | expired | finish => contradiction
  | merge _ m _ =>
    have hh := height_lt Y s ν (E.next Y m) P
    rw [E.next_size Y m] at hh
    exact hh.trans_le (Nat.le_add_right _ _)
  | update _ _ he =>
    exact Nat.add_lt_add_left (after_update he) _

/-- A constant-posterior trace cannot require an additional step once
the initial height has been spent. The last step includes the last
cover update, on both expiration and success. -/
theorem completes (hn : 2 ≤ n) (e : ℕ → Epoch g ι) (p : ℕ → Store (Index n) n)
    (k : ∀ t, Tick Y s μ ν (e t) (p t))
    (he : ∀ t < n^15, (k t).continues → e (t+1) = (k t).epoch)
    (hp : ∀ t < n^15, (k t).continues → p (t+1) = (k t).store) :
    ∃ t < n^15, ¬(k t).continues := by
  by_contra! h
  have hh (t : ℕ) (ht : t ≤ n^15) :
      height Y s ν (e t) (p t) + t ≤ height Y s ν (e 0) (p 0) := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      specialize ih (by omega)
      have hc := h t ht
      rw [he t ht hc, hp t ht hc]
      have hd := (k t).decrease hc
      omega
  have hi := hh _ le_rfl
  have hf := height_le Y s ν (e 0) (p 0) hn
  omega

end
end SFM.FilterSweep.Control
