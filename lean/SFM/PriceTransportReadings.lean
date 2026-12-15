module

public import SFM.PriceTransportSource
public import SFM.PriceTransportAdjustmentFits
public import SFM.RepairSignals

/-!
# The two readings of one exterior experiment

The first reading is unchanged. The second adds a random comparison
selected from the installed cuts by its measured mass. The activation
weights are precisely those used by the setting, and are drawn from a
prior-independent finite list.
-/

@[expose] public section
namespace SFM.PriceTransport.Register.Source
open Finset Slab SlabSlack LiveProgress MeasuredSample InformationCost
open FiniteMenu RestrictionAudit
open scoped Classical
noncomputable section

variable {n m k : ℕ} {s : Budget.Scale}

theorem switch_calls (h : Large s n) {q : ℕ} (hq : (q : ℝ) ≤ s.p 1) :
    ((max q (8 * Threshold.levels n + 4) : ℕ) : ℝ) ≤ s.p 1 := by
  have hd : 8 * Threshold.levels n + 4 ≤ overhead n := by
    have ht := Threshold.positive n
    change _ ≤ 2^20 * Threshold.levels n
    omega
  rw [Nat.cast_max]
  exact max_le hq ((Nat.cast_le.mpr hd).trans h.unit_cost)

theorem switch_bits (h : Large s n) {b z : ℕ} (hb : b ≤ n^10) (hz : z ≤ n^48) :
    max b (2 * Threshold.levels n + z) + 1 ≤ n^49 := by
  have hn := h.hn
  have hp : 0 < n := by omega
  have h₁ : 2 * Threshold.levels n ≤ n := by
    have ha : overhead n ≤ n := by
      simpa only [pow_one] using Repair.Limits.overhead_pow h 1 (by decide)
    unfold overhead at ha
    change 2 * Sparse.levels (2*n) ≤ n
    omega
  have h₂ : n^10 ≤ n^48 := Nat.pow_le_pow_right hp (by decide)
  have h₃ : n ≤ n^48 := Nat.le_self_pow (by decide) n
  have h₄ : 32 * n^48 ≤ n^49 := by
    rw [pow_succ' n 48]
    exact Nat.mul_le_mul_right _ hn
  omega

variable {ι σ β Ω : Type} [Fintype ι] [Fintype σ]
    [DecidableEq ι] [LinearOrder β]
    {D : Layout (Fin k) ι σ} {r : Fin k ↪ β} {t : Slab.Scale ι}
    {x : Ω → Table (Fin n)} {hist : History (Fin n)}
    {V : Frame D r t Ω} (X : Source s n m x hist V) (h : V.Positive)

theorem unchanged (o : Ω) : (V.reference.family h).repPrice o = balanced (V.V o).g := by
  have he : (V.reference.family h).μ.vector ((V.reference.family h).b o) = (V.V o).b := by
    funext i
    simp [Frame.Setting.family,Frame.reference,Law.vector,Slab.average]
  rw [Family.repPrice,he]
  rfl

def reference (large : Large s n) :
    Paid s n m x hist (V.reference.family h) where
  d := X.d
  q := X.q
  b := X.b
  M := V.M
  timed := X.timed
  calls := X.calls
  bits := X.bits.trans (Nat.pow_le_pow_right (by have := large.hn; omega) (by decide))
  stock := mem_union_left _ X.stock
  allowance o ho := le_add_of_nonneg_right (mul_nonneg (s.nn _) (V.nonneg o ho))
  bound o ho i := by
    have hm := V.M_nn o ho
    linarith only [hm, X.bound o ho i]
  bias o ho := by
    rw [unchanged h]
    exact X.bias o ho

variable {W : Type} [Fintype W] [DecidableEq W] {M : Global n}
    (A : BaseField.Execution V s W) (z : Ω) {a : ℤ} (pay : A.plan.Payment a)
    (ρ : Labels (Fin n) (Fin k))

def motion (large : Large s n) (hk : k ≤ n) (hi : Fintype.card ι ≤ n)
    (ha : a < 512) (he : ∀ o ∈ V.ν.support, (V.V o).f = RestrictionAudit.table ρ (x o))
    (ho : RestrictionAudit.expand ρ ∅ ∈ hist) (hs : ∀ o ∈ V.ν.support, A.Shared z o)
    (hc : A.Covers z) (R : (A.setup z).Record D.A (RestrictionAudit.expand ρ) M hist)
    (hcut : Fintype.card (A.setup z).Address ≤ n^48)
    (hp : ∀ w, Listed (Global.stockAt n).numbers (A.p w)) :
    Paid s n m x hist ((A.plan.setting pay).family h) := by
  have hl : Fintype.card ι ≤ 2 ^ Threshold.levels n :=
    hi.trans ((Nat.le_mul_of_pos_left n (by decide : 0 < 2)).trans (Threshold.long n).le)
  let b := A.shifts z (RestrictionAudit.expand ρ)
  have hb : b ∈ shifts n ι := mem_biUnion.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),
    Adjustment.available R hcut (Global.stockAt n) (Global.sized_at n) hp⟩
  have ht := Adjustment.run R hl ho (Competitor.partition_of_perm D (.refl _)).separate
    (fun _ hf => RestrictionAudit.submodular ρ hf)
  have hx (o) (ho : o ∈ V.ν.support) : V.M o ≤ V.M o + s.p 512 * V.B o :=
    le_add_of_nonneg_right (mul_nonneg (s.nn _) (V.nonneg o ho))
  refine ⟨X.d.subtract b,_,_,fun o => V.M o + s.p 512 * V.B o,
    PairDraw.subtract_timed X.timed ht,switch_calls large X.calls,
    switch_bits large X.bits hcut,mem_union_right _ (mem_image.mpr
      ⟨(X.d,b),mem_product.mpr ⟨X.stock,hb⟩,rfl⟩),
    fun _ _ => le_rfl,?_,?_⟩
  · intro o hu i
    refine PairDraw.subtract_bound (fun j => (X.bound o hu j).trans (hx o hu)) ?_ i
    intro j
    have hd : 2 * s.p a ≤ s.p 512 :=
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 32) (s.nn _)).trans (s.step_le ha)
    have hf : Adjustment.table (RestrictionAudit.expand ρ) (x o) = (V.V o).f := (he o hu).symm
    have hg := BaseField.Execution.shifts_bound pay (hs o hu) hf hc hu j
    exact (mul_le_mul_of_nonneg_left hg zero_le_two).trans
      ((mul_assoc (2:ℝ) _ _).symm.le.trans ((mul_le_mul_of_nonneg_right hd
        (V.nonneg o hu)).trans (le_add_of_nonneg_left (V.M_nn o hu))))
  · intro o hu
    refine le_trans ?_ ((X.bias o hu).trans (mul_le_mul_of_nonneg_left (hx o hu) (s.nn _)))
    apply le_of_eq
    refine sum_congr rfl fun i _ => ?_
    have hf : Adjustment.table (RestrictionAudit.expand ρ) (x o) = (V.V o).f := (he o hu).symm
    rw [BaseField.Execution.shifts_mean pay (hs o hu) hf h i,PairDraw.subtract_mean]
    exact congrArg abs (sub_sub_sub_cancel_right _ _ _)

end
end SFM.PriceTransport.Register.Source
