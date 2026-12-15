module

public import SFM.MeasuredSampleStock
public import SFM.BucketAccuracy

/-!
# The absolute pilot as an exact finite-menu policy

The menu, policy and both budgets are chosen independently of the
unknown table. The guarantees are on its physical execution. Sign and
payment hold for every branch. The probability of a bad calibration is
small and the conditional first moment is accurate at every observed
valid calibration. The same tape is used for these assertions.
-/

@[expose] public section
namespace SFM.MeasuredSample.Pilot

open Finset Kernels PolicyTrace SampleGrid Bucket SignBase
open scoped Classical
noncomputable section

variable {α δ : Type} [Fintype α] [DecidableEq α] [LinearOrder δ]
    {h : History α} {G : Forms α} {q b L R k J n : ℕ} {C : ℝ}
    {s : α ↪ δ} {a : Strategy G (report α (Mark α)) h q b}

def Accurate (a : Strategy G (report α (Mark α)) h q b) (s : α ↪ δ)
    (L J : ℕ) (ε : ℝ) : Prop :=
  ∀ x : Input α, x.val ∅ = 0 →
    (∀ u : Bits b,
      let z := (physical a x).sample u
      let c : Form (Finset α) × Mark α := z.answer
      calls z.log ≤ q ∧ PolicyTrace.signals z.log ≤ b ∧
        c.1.Supported (addresses h z.log) ∧
        signedOutput (greedyOn s x.val univ) L J (decoded a x u) ∧
        agrees (greedyOn s x.val univ) c.2) ∧
    expectation a x (fun z => outside (benchmark s x.val) (limit L (benchmark s x.val)) z.1) ≤ ε ∧
    ∀ M, benchmark s x.val ≤ M → 0 < probability a x M →
      (∑ i, |conditional a x M (value (cap L J M) i) - greedyOn s x.val univ i|) ≤ ε * M

theorem Law.accurate (ha : Law a s L R k J)
    (hn : 0 < n) (hN : Fintype.card α ≤ n) (hsize : n < 2^L) (hL : 0 < L)
    (hR : 16 ≤ R) (hC : 0 < C) (hk : (L : ℝ) * C ≤ k) (hJ : (L : ℝ) * (C+1) ≤ J) :
    Accurate a s L J ((n : ℝ)^(-C)) := by
  intro x hx
  refine ⟨fun u => ?_, ?_, fun M hM hp => ?_⟩
  · obtain ⟨hc, hs, hpaid⟩ := Realizes.caps ha x u
    have ht := Realizes.path ha x (pilot_paths s x.val L R k J) u
    exact ⟨hc, hs, hpaid.1, Realizes.path ha x (signed_paths s x.val L R k J) u, ht.2⟩
  · rw [ha.marginal x (outside (benchmark s x.val) (limit L (benchmark s x.val)))]
    exact calibration_accuracy s x.property hx hn hN hsize hL hR hC hk
  · simp only [ha.conditional x hp]
    exact sampling_accuracy s x.property hx hn hN hsize hL hC hJ hM

/-- Explicit parameters from the absolute sampling estimate. The visible
query bound is independent of the signal count and holds pathwise. -/
theorem physical_pilot (s : α ↪ δ) (hn : 0 < n) (hN : Fintype.card α ≤ n) (hC : 0 < C) :
    let L := Nat.clog 2 (2*n)
    let k := ⌈(L : ℝ) * C⌉₊
    let J := ⌈(C+5) * (L : ℝ)⌉₊
    ∀ G : Forms α, stock α L 16 k J ⊆ G → ∀ h : History α,
      ∃ a : Strategy G (report α (Mark α)) h
          ((2*k+1) * (2048 * L^2 + 64) + (12*L + 14 + J * (4 + 4*L)))
          (signals α L 16 k J),
        Law a s L 16 k J ∧ Accurate a s L J ((n : ℝ)^(-C)) := by
  intro L k J G hG h
  have hl : 0 < L := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < 2 * n)
  have hs : n < 2 ^ L :=
    (show n < 2 * n by omega).trans_le (Nat.le_pow_clog (by decide : 1 < 2) _)
  have hj : (L : ℝ) * (C + 1) ≤ J := by
    refine le_trans ?_ (Nat.le_ceil ((C + 5) * (L : ℝ)))
    linarith only [Nat.cast_nonneg (α := ℝ) L]
  obtain ⟨a, ha⟩ := available s (hN.trans hs.le) hG h
  exact ⟨a, ha, ha.accurate hn hN hs hl le_rfl hC (Nat.le_ceil _) hj⟩

end
end SFM.MeasuredSample.Pilot
