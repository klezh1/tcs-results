module

public import SFM.MeasuredSampleBinCap

/-!
# Uniform resource bounds independent of the size of one bin
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh.Bin

open Finset SignBase CountSort PriceTransport Travel
open scoped Classical
noncomputable section

variable {α ι β δ κ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    [LinearOrder β] [LinearOrder δ] {p : Bin α ι β δ}
    {f : Table α} {n L J P : ℕ} {C : ℝ} {a : Records ι}

/-- Bounds for an invocation, then for one installation with all its
occupied groups. The group bound P can be taken as 8z+1 for z fields. -/
def maxCalls (L J : ℕ) := max (max (sampleCost L J) (8*L+4)) (3*L)
def maxBits (n L J P : ℕ) :=
  max (max (drawBits n L J) (2*L + 2*L + 2) + 2 + P) (L+1+P*2) + 2
def maxSetup (L R k P : ℕ) := P * (setupCost L R k + (4*L+1))
def maxSetupBits (n L R k P : ℕ) := P * calibBits n L R k
def maxFactor (L J P : ℕ) := factor L J L (2*(L : ℝ)+1) P

theorem maxFactor_nonneg (L J P : ℕ) : 0 ≤ maxFactor L J P :=
  factor_nonneg _ _ (by positivity) (by positivity) (by positivity)

omit [DecidableEq ι] in
theorem Rate.depth_le (u : Rate ι n L J C) : depth ι ≤ L :=
  Nat.clog_le_of_le_pow (u.size.trans u.logs.le)

omit [DecidableEq ι] in
theorem Rate.width_le (u : Rate ι n L J C) : logFactor ι ≤ 2*(L : ℝ)+1 := by
  have h : Fintype.card ι ≤ 2 ^ L := (Nat.le_succ _).trans (u.size.trans u.logs.le)
  have h' : Nat.clog 2 (Fintype.card ι ^ 2) ≤ 2 * L := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h _
  unfold logFactor
  exact add_le_add_left (by exact_mod_cast h') _

omit [DecidableEq ι] in
theorem Rate.calls_le (u : Rate ι n L J C) : calls ι L J ≤ maxCalls L J := by
  have := u.depth_le
  unfold calls layerCost maxCalls
  omega

omit [LinearOrder β] [LinearOrder δ] [Fintype α] in
theorem bits_le (p : Bin α ι β δ) (u : Rate ι n L J C)
    (hc : (occupied p.key).card ≤ P) : p.bits L J ≤ maxBits n L J P := by
  have hd := u.depth_le
  have hs : drawBits (Fintype.card ι + 1) L J ≤ drawBits n L J := by
    have := u.size
    unfold drawBits
    dsimp only
    gcongr
  have hk : (CountMotion.names p.key).card = (occupied p.key).card * 2 := by
    simp [CountMotion.names,occupied]
  unfold bits layerBits correctionBits maxBits
  omega

omit [LinearOrder β] [LinearOrder δ] [Fintype α] in
theorem setup_le (p : Bin α ι β δ) (u : Rate ι n L J C) (R k : ℕ)
    (hc : (occupied p.key).card ≤ P) :
    (occupied p.key).card * (setupCost L R k + (4 * depth ι + 1)) ≤ maxSetup L R k P := by
  have := u.depth_le
  unfold maxSetup
  gcongr

omit [LinearOrder β] [LinearOrder δ] [Fintype α] in
theorem setupBits_le (p : Bin α ι β δ) (u : Rate ι n L J C) (R k : ℕ)
    (hc : (occupied p.key).card ≤ P) :
    (occupied p.key).card * calibBits (Fintype.card ι + 1) L R k ≤ maxSetupBits n L R k P := by
  have := u.size
  unfold maxSetupBits calibBits
  gcongr

variable [Fintype κ] (M : κ → Finset ι)

theorem Correct.uniform_bound (ha : p.Correct f a L) (u : Rate ι n L J C)
    (hf : IsSubmodular f) (hc : (occupied p.key).card ≤ P)
    (hkey : p.key = count M) (hr : Respects M p.rep) (hk : Concentrated p.key p.rep) :
    p.total a L J f ≤ maxFactor L J P *
      (mass p.rep (p.priceVector f) + energy M (p.table f) (p.priceVector f)) := by
  refine (ha.total_bound M J hf hkey hr hk).trans (mul_le_mul_of_nonneg_right
    (factor_mono L J (by positivity) (by unfold logFactor; positivity) (by positivity)
      (Nat.cast_le.mpr u.depth_le) u.width_le (Nat.cast_le.mpr hc)) ?_)
  exact add_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
    (energy_nonneg M (isBase_greedyOn p.source (p.sub f hf) (p.zero f)))

end
end SFM.MeasuredSample.Mesh.Bin

