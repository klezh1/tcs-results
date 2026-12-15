module

public import SFM.LiveProgress
public import SFM.FiniteMenuGrid

/-!
# Zero tests and volume comparisons on the actual menu

The newly selected numerator and denominator need only have been paid
at the reached history. A common positive factor (for example twice
the window height) is allowed in both forms. A comparison is made on
the original forms, never on the quotient of two approximate readings.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab SlabSlack Kernels FiniteMenu
noncomputable section

variable {Q : Type} [Fintype Q] {Ω : Type*}

/-- The larger menu K includes the terminal grid comparisons. -/
structure Reply (ν : Law Ω) (f : Ω → Q → ℝ) (K : Finset (Form Q)) (l : List Q) where
  signs : Menu.Signs ↥K
  same : ∀ o ∈ ν.support, signs = FiniteMenu.observe K (f o) l

namespace Reply
variable {ν : Law Ω} {f : Ω → Q → ℝ} {K F : Finset (Form Q)} {l : List Q}
  (v : Reply ν f K l)

def Paid (F : Finset (Form Q)) (z : Ω → ℝ) : Prop :=
  ∃ a ∈ F, a.Supported l ∧ ∀ o ∈ ν.support, a.eval (f o) = z o

include v in
theorem zero {z : Ω → ℝ} (ha : Paid (ν := ν) (f := f) (l := l) K z)
    {o u : Ω} (ho : o ∈ ν.support) (hu : u ∈ ν.support) :
    z o = 0 ↔ z u = 0 := by
  obtain ⟨a, hm, hs, he⟩ := ha
  rw [← he o ho, ← he u hu]
  exact zero_congr hm hs ((v.same o ho).symm.trans (v.same u hu))

theorem mesh (s : Budget.Scale) {n : ℕ} (hn : s.n = n) :
    ((n ^ 202 : ℕ) : ℝ) * s.p (-6464000000) = 1 := by
  rw [Nat.cast_pow, ← hn, ← InternalPrice.Rates.power, s.mul]
  exact s.pzero

private theorem compare {a b : Form Q} {n j : ℕ} (s : Budget.Scale) (hn : s.n = n)
    (x : Q → ℝ) {c z d : ℝ} (hc : 0 < c) (ha : a.eval x = c * z)
    (hb : b.eval x = c * d) :
    (cut a b (n ^ 202) (j : ℤ)).eval x ≤ 0 ↔
      z - (j : ℝ) * s.p (-6464000000) * d ≤ 0 := by
  have hn' : 0 < (n : ℝ) := hn ▸ (zero_lt_one.trans_le s.one_le)
  have hm : 0 < ((n ^ 202 : ℕ) : ℝ) := by rw [Nat.cast_pow]; exact pow_pos hn' _
  have he : (cut a b (n ^ 202) (j : ℤ)).eval x =
      (((n ^ 202 : ℕ) : ℝ) * c) * (z - (j : ℝ) * s.p (-6464000000) * d) := by
    rw [cut, Form.eval_combine, Rat.cast_natCast, Rat.cast_neg, Rat.cast_intCast,
      Int.cast_natCast, ha, hb]
    calc
      _ = ((n ^ 202 : ℕ) : ℝ) * (c * z) -
          ((n ^ 202 : ℕ) : ℝ) * s.p (-6464000000) * c * j * d := by
        rw [mesh s hn]
        ring
      _ = _ := by ring
  rw [he]
  exact ⟨fun h => le_of_not_gt fun hp => (mul_pos (mul_pos hm hc) hp).not_ge h,
    fun h => mul_nonpos_of_nonneg_of_nonpos (mul_pos hm hc).le h⟩

include v in
theorem ratio_signs {s : Budget.Scale} {n : ℕ} (hn : s.n = n)
    (hg : grid F (n ^ 10) (n ^ 202) ⊆ K) {c : ℝ} (hc : 0 < c)
    {z d : Ω → ℝ}
    (ha : Paid (ν := ν) (f := f) (l := l) F (fun o => c * z o))
    (hb : Paid (ν := ν) (f := f) (l := l) F (fun o => c * d o))
    (o : Ω) (ho : o ∈ ν.support) (u : Ω) (hu : u ∈ ν.support)
    (j : ℕ) (hj : j ≤ n ^ 212) :
      (z o - (j : ℝ) * s.p (-6464000000) * d o ≤ 0 ↔
       z u - (j : ℝ) * s.p (-6464000000) * d u ≤ 0) := by
  obtain ⟨a, am, asup, av⟩ := ha
  obtain ⟨b, bm, bsup, bv⟩ := hb
  have hupp : (j : ℤ) ≤ ((n ^ 202 * n ^ 10 : ℕ) : ℤ) := by
    rw [← pow_add]
    exact Int.ofNat_le.mpr hj
  have hlo : -((n ^ 202 * n ^ 10 : ℕ) : ℤ) ≤ (j : ℤ) :=
    (neg_nonpos.mpr (Int.natCast_nonneg _)).trans (Int.natCast_nonneg _)
  have he := (sign_congr (hg (cut_mem am bm hlo hupp)) (cut_supported asup bsup _ _)
    ((v.same o ho).symm.trans (v.same u hu))).2
  rwa [compare s hn (f o) hc (av o ho) (bv o ho),
    compare s hn (f u) hc (av u hu) (bv u hu)] at he

end Reply

variable {α ι σ β W : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}
  {A : Frame D r t Ω} {f : Ω → Q → ℝ} {K F : Finset (Form Q)} {l : List Q}

theorem Frame.common_sign (v : Reply A.ν f K l)
    (hp : Reply.Paid (ν := A.ν) (f := f) (l := l) K A.θ) : A.CommonSign :=
  fun _ ho _ hu => (v.zero hp ho hu).mp

theorem Frame.Windows.from_reply [Fintype W] (B : A.Windows W)
    (v : Reply A.ν f K l) {s : Budget.Scale} {n : ℕ} (hn : s.n = n)
    (hg : grid F (n ^ 10) (n ^ 202) ⊆ K) {c : ℝ} (hc : 0 < c)
    (ha : Reply.Paid (ν := A.ν) (f := f) (l := l) F (fun o => c * B.weighted o))
    (hb : Reply.Paid (ν := A.ν) (f := f) (l := l) F (fun o => c * A.θ o))
    (hl : ∀ o ∈ A.ν.support, 0 ≤ B.weighted o)
    (hu : ∀ o ∈ A.ν.support, B.weighted o ≤ s.n ^ 10 * A.θ o) : B.Grid s :=
  ⟨hl, hu, n, hn, v.ratio_signs hn hg hc ha hb⟩

end
end SFM.LiveProgress
