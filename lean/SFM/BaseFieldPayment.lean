module

public import SFM.BaseFieldBooking
public import SFM.InternalPriceCanonical
import Mathlib.Tactic.Positivity

/-!
# Payment for every possible activation order

The same measured inequality applies before and after the permutation
tapes and cut indices are known. The calibration charge is attached to
the absorbed anchors, and the scalar and metric bounds use the actual
endpoints inside their window.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Slab SlabSlack LiveProgress PressureAssembly Interleave InternalPrice
noncomputable section

variable {α ι W : Type} [Fintype W] {s : Budget.Scale} {n : ℕ}

def transfer {a b : W → List (Instruction α ι)} (H : Install.Family s n b)
    (he : ∀ w, (a w).map Instruction.anchor = b w) : Install.Family s n a where
  positions := H.positions
  depth := H.depth
  keys := H.keys
  empty w h := by
    have hh := (he w).trans (H.empty w h)
    simpa only [List.map_eq_nil_iff] using hh
  total := H.total
  levels := H.levels
  width := H.width
  length w := by simpa only [← he w,List.length_map] using H.length w
  passes w I hI := H.passes w I.anchor (by rw [← he]; exact List.mem_map_of_mem hI)
  ground w I hI := H.ground w I.anchor (by rw [← he]; exact List.mem_map_of_mem hI)
  capped w I hI := H.capped w I.anchor (by rw [← he]; exact List.mem_map_of_mem hI)

namespace Booking

variable {σ β Ω : Type} [Fintype α] [Fintype ι] [Fintype σ]
    [DecidableEq α] [DecidableEq ι] [LinearOrder β]
    {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}
    {V : Frame D r t Ω}
    {B Z : W → Type} [∀ w, Fintype (B w)] [∀ w, DecidableEq (B w)]
    [∀ w, Fintype (Z w)] {R : ∀ w, Scene α ι (B w) (Z w)}
    {l : W → List ι} {T : ∀ w, (R w).Design (l w)}
    {P : W → Finset α} {X : V.Windows W}
    (S : Booking T X P s) {L : ℝ}

structure Funding (L : ℝ) : Prop where
  charged : ∀ o ∈ V.ν.support, ∑ w, X.prob w * S.L (V.V o).f w ≤ s.p 200 * V.B o
  ordered : ∀ o ∈ V.ν.support, ∑ w, X.prob w * S.M (V.V o).f w ≤ L * V.B o

theorem funding (a : W → ℝ) (ha : ∀ w, 0 < a w ∧ a w ≤ s.p 199)
    (h : ∀ w, (R w).Segment (P w) (l w)) (ho : ∀ w, (R w).Ordered (l w))
    (hl : L ≤ s.p 1)
    (hp : ∀ o ∈ V.ν.support, ∑ w, X.prob w *
      (S.M (V.V o).f w + S.L (V.V o).f w / a w) ≤ L * V.B o) :
    S.Funding L := by
  have hn (o : Ω) (w : W) : 0 ≤ S.L (V.V o).f w := (T w).l_nn (V.V o).submodular _
  have hm (o : Ω) (w : W) : 0 ≤ S.M (V.V o).f w :=
    (T w).m_nn (h w) (ho w) (V.V o).submodular _
  constructor
  · intro o ho'
    have hx := (hp o ho').trans (mul_le_mul_of_nonneg_right hl (V.nonneg o ho'))
    have hh := mul_le_mul_of_nonneg_left hx (s.nn 199)
    rw [← mul_assoc,s.mul,mul_sum] at hh
    refine le_trans (sum_le_sum fun w _ => ?_) hh
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (X.nn w)
    exact (mul_div_cancel₀ (S.L (V.V o).f w) (ha w).1.ne').symm.le.trans
      (mul_le_mul (ha w).2 (le_add_of_nonneg_left (hm o w))
        (div_nonneg (hn o w) (ha w).1.le) (s.nn _))
  · intro o ho'
    refine (sum_le_sum fun w _ => ?_).trans (hp o ho')
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (div_nonneg (hn o w) (ha w).1.le)) (X.nn w)

variable [DecidableEq W] {v : W → List ι} (hv : ∀ w, (T w).Allowed (v w))
    (U : Padding D.A l P D.order)

theorem payment (H : S.Funding L) : (S.execution hv U).plan.Payment 200 := by
  intro o ho
  change ∑ w, X.prob w *
    measuredBill D.A (V.V o).f ((S.book hv).phase w) ((S.book hv).acts w) ≤ _
  simp_rw [S.measured hv]
  exact H.charged o ho

theorem orders (H : S.Funding L) (o : Ω) (ho : o ∈ V.ν.support) :
    let G := (S.execution hv U).plan.setting (S.payment hv U H)
    G.μ.mean (fun j => orderLoss (V.V o) (G.b o j)) ≤ L * V.B o := by
  let J := (S.execution hv U).plan
  change J.μ.mean (fun j => orderLoss (V.V o) (J.prices o j)) ≤ _
  rw [J.average_loss]
  exact (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (S.path_bound hv U o w)
    (X.nn w)).trans (H.ordered o ho)

def installed (H : Install.Family s n (fun w => (T w).acts)) (z : Ω) :
    Install.Family s n ((S.execution hv U).acts z) := transfer H (S.anchor hv)

theorem registered {a : List (Instruction α ι)} (ha : ∀ w, (T w).acts ⊆ a) (z : Ω) :
    ∀ w, ∀ I ∈ (S.execution hv U).acts z w, I.anchor ∈ a := by
  intro w I hi
  apply ha w
  rw [← S.anchor hv]
  exact List.mem_map_of_mem hi

theorem exterior (hc : ∀ w, ∀ i ∈ l w, ∀ j ∈ l w,
    t.cost (some i) (some j) ≤ (R w).cost i j) (z : Ω) :
    ∀ w, ∀ I ∈ (S.execution hv U).acts z w, ∀ i ∈ I.old, ∀ j ∈ I.old,
      t.cost (some i) (some j) ≤ (S.execution hv U).metric z w i j := by
  intro w I hI i hi j hj
  have h := ((S.book hv).ledger w).interior I hI
  exact hc w i (h hi) j (h hj)

end Booking
end
end SFM.BaseField
