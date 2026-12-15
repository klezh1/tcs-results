module

public import SFM.BaseFieldSupport
import Mathlib.Tactic.Positivity

/-!
# Paying for all changes inside one position

Every base of the local quotient attains the common score. This remains
true when its ground contains inactive labels at other positions. The
transport test therefore bounds the full price diameter with no loss.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport PriceTransport.Pass Slots Widths SignBase
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {R : Scene α ι B Z} {P : Finset α} {l m : List ι} {f : Finset α → ℝ}

def Tied (R : Scene α ι B Z) (l : List ι) :=
  ∃ x, ∀ i ∈ l, R.q (R.label i) = x

theorem Tied.perm (h : R.Tied l) (hp : l.Perm m) : R.Tied m := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,fun i hi => hx i (hp.mem_iff.mpr hi)⟩

theorem Tied.ordered (h : R.Tied l) : R.Ordered l := by
  obtain ⟨x,hx⟩ := h
  exact List.pairwise_of_forall_mem_list fun i hi j hj => (hx j hj).le.trans (hx i hi).ge

theorem Tied.cut (h : R.Tied l) (P : Finset α) (f : Finset α → ℝ) (t : ℝ) :
    R.localTable f P l (upperSet R.q t) + R.localTable f P l (upperSet R.q t)ᶜ =
      R.localTable f P l univ := by
  obtain ⟨x,hx⟩ := h
  unfold localTable quotient expand
  by_cases ht : t ≤ x
  · rw [List.filter_eq_self.mpr (by intro i hi; simp [hx i hi,ht]),
      List.filter_eq_nil_iff.mpr (by intro i hi; simp [hx i hi,ht])]
    simp [cover]
  · rw [List.filter_eq_nil_iff.mpr (by intro i hi; simp [hx i hi,ht]),
      List.filter_eq_self.mpr (by intro i hi; simp [hx i hi,ht])]
    simp [cover]

theorem Tied.support (h : R.Tied l) {y : B → ℝ} (hy : IsBase (R.localTable f P l) y) :
    lovasz (R.localTable f P l) R.q = ∑ i, R.q i * y i := by
  rw [← sub_eq_zero,← lovasz_residual,lovasz,residual_univ hy,mul_zero,zero_add]
  apply sum_eq_zero
  intro t _
  apply mul_eq_zero_of_right
  rw [Widths.residual]
  linarith only [hy.2,hy.1 (upperSet R.q t),hy.1 (upperSet R.q t)ᶜ,
    sum_add_sum_compl (upperSet R.q t) y,h.cut P f t]

variable {Z' : Type} [Fintype Z'] (W : R.Witness Z')

def Witness.tieRate (W : R.Witness Z') := 128 * W.C * (mult Z')^3

theorem Witness.tieRate_pos [Nonempty Z'] (W : R.Witness Z') : 0 < W.tieRate := by
  have hc := zero_lt_one.trans_le W.one
  have hz := zero_lt_one.trans_le (mult_ge Z')
  unfold Witness.tieRate
  positivity

theorem Tied.diameter_bound [Nonempty Z'] (h : R.Tied l) (hf : IsSubmodular f) :
    diameter R.D (R.localTable f P l) ≤ W.tieRate * W.J f P l := by
  classical
  have hu : IsSubmodular (R.localTable f P l) :=
    quotient_submodular R.atom P l R.label R.disjoint hf
  have he : R.localTable f P l ∅ = 0 := quotient_empty _ _ _ _ _
  have hd (i j : B) :
      R.D i j ≤ W.C * univ.sup' univ_nonempty (fun w => |W.z w i - W.z w j|) := by
    obtain ⟨w,hw⟩ := W.separates i j
    exact hw.trans (mul_le_mul_of_nonneg_left
      (le_sup' (fun w => |W.z w i - W.z w j|) (mem_univ w)) (zero_le_one.trans W.one))
  obtain ⟨p,q,hpq⟩ := diameter_attained R.D (R.localTable f P l)
  have hp := isBase_greedyOn p.toEmbedding hu he
  have hq := isBase_greedyOn q.toEmbedding hu he
  have hr := Transport.test hu he hq (h.support hq) hp W.z R.metric.nonneg W.one hd
    (inv_pos.mpr W.tieRate_pos).le le_rfl
  rw [Transport.loss,h.support hp,sub_self,add_zero] at hr
  rw [hpq]
  exact (inv_mul_le_iff₀ W.tieRate_pos).mp hr

end
end SFM.BaseField.Scene
