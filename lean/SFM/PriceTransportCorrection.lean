module

public import SFM.PriceTransportBundle
public import SFM.PriceTransportEnvelope

/-!
# Paying for a change of order inside exact-score ties

Two properties of the tie draw suffice. Its mean reverses the
tie-local count sort in projection, and it always has a measured
scalar magnitude. Thus it also bounds any increase in the active
mass charged by the binned sampler. Both effects are paid for by
one envelope in the reference order.
-/

@[expose] public section
namespace SFM.PriceTransport.Correction
open Finset MeasuredSample MeasuredSample.Mesh Travel
open scoped Classical
noncomputable section

variable {ι α : Type} [Fintype ι] [DecidableEq ι]
    {f : Table α} {v w : Scalar α ι} {M : ℝ}

theorem l1 (hv : Realized v f) (hm : 0 ≤ M) :
    ∑ i, |v f (Bucket.value M i)| ≤ M := by
  have hl (z : Bucket.Mark ι) : ∑ i, |Bucket.value M i z| ≤ M := by
    rcases z with _|⟨j,b⟩
    · simpa only [Bucket.value,abs_zero,sum_const_zero] using hm
    · cases b <;> simp [Bucket.value,apply_ite abs,abs_of_nonneg hm]
  calc
    _ ≤ ∑ i, ∑ z, |probability v f z * Bucket.value M i z| := by
      refine sum_le_sum fun i _ => ?_
      rw [← hv.law]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, probability v f z * M := by
      rw [sum_comm]
      refine sum_le_sum fun z _ => ?_
      simp only [abs_mul,abs_of_nonneg (hv.nn z), ← mul_sum]
      exact mul_le_mul_of_nonneg_left (hl z) (hv.nn z)
    _ = M := by rw [← sum_mul,hv.sum,one_mul]

variable {r : ι → Option ι} {g y : ι → ℝ}

theorem shifted (hw : Realized w f) (hm : 0 ≤ M)
    (he : ∀ i, w f (Bucket.value M i) = group r g i - group r y i) :
    mass r y ≤ mass r g + M := by
  refine le_trans ?_ (add_le_add le_rfl (l1 hw hm))
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [he,abs_sub_comm]
  linarith only [abs_sub_abs_le_abs_sub (group r y i) (group r g i)]

theorem estimate {a b E T F H : ℝ}
    (ha : mass r y ≤ mass r g + b)
    (he : 0 ≤ E) (ht : 0 ≤ T) (hf : 0 ≤ F) (hh : 0 ≤ H)
    (hc : a ≤ F * (mass r y + E)) (hb : b ≤ H * T) :
    a + b ≤ (F+1)*(H+1)*(mass r g + E + T) := by
  have hg : 0 ≤ mass r g := sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ ≤ F * (mass r g + H*T + E) + H*T := by
      refine add_le_add (hc.trans (mul_le_mul_of_nonneg_left ?_ hf)) hb
      linarith only [ha,hb]
    _ ≤ _ := by
      have h : 0 ≤ (F+1)*H*(mass r g + E) + (mass r g + E) + (F+1)*T :=
        by positivity
      linarith only [h]

variable [Fintype α] [DecidableEq α] {h : History α}
    {A B : Table α → ℝ} {d b : ℕ} {ε : ℝ}

theorem accuracy (hv : Piece h d A v) (hw : Piece h b B w) (hf : IsSubmodular f)
    (hε : 0 ≤ ε)
    (ha : ∑ i, |group r y i - v f (Bucket.value (A f) i)| ≤ ε * A f)
    (he : ∀ i, w f (Bucket.value (B f) i) = group r g i - group r y i) :
    ∑ i, |group r g i - MeasuredSample.Mesh.join A B v w f (Bucket.value (A f + B f) i)|
      ≤ ε * (A f + B f) := by
  refine le_trans ?_ (ha.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (hw.nonneg f hf)) hε))
  refine sum_le_sum fun i _ => ?_
  rw [hv.add_moment hw hf,he]
  exact le_of_eq (congrArg (fun x : ℝ => |x|) (by ring))

end
end SFM.PriceTransport.Correction
