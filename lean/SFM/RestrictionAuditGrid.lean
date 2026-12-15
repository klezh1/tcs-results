module

public import SFM.InternalPriceTranscript
public import SFM.FiniteMenuGrid

/-!
# What a paid sign vector discloses about a price

At a fixed transcript each relevant price and denominator are affine
forms on purchased addresses. Comparing one signed grid cut at a time
gives the exact internal resolution predicate. The value of the
coefficient itself need never be made public.
-/

@[expose] public section
namespace SFM
open Finset Kernels FiniteMenu
open scoped Classical
noncomputable section

namespace RestrictionAudit

variable {Q : Type} [Fintype Q] {n : ℕ}

theorem signed_eval (a b : Form Q) (x : Q → ℝ) (hn : 0 < (n : ℝ)) (l : ℕ) :
    (cut a b (n ^ 202) ((l : ℤ) - ((n ^ 212 : ℕ) : ℤ))).eval x ≤ 0 ↔
      a.eval x - (-((n : ℝ)^10) + l * ((n : ℝ)^202)⁻¹) * b.eval x ≤ 0 := by
  have hp := pow_pos hn 202
  have he :
      (cut a b (n ^ 202) ((l : ℤ) - ((n ^ 212 : ℕ) : ℤ))).eval x =
        (n : ℝ)^202 * (a.eval x - (-((n : ℝ)^10) + l * ((n : ℝ)^202)⁻¹) * b.eval x) := by
    rw [cut, Form.eval_combine, Rat.cast_natCast, Rat.cast_neg, Rat.cast_intCast,
      Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_pow, Nat.cast_pow,
      show 212 = 202 + 10 by decide, pow_add]
    generalize hh : (n : ℝ)^202 = d at hp ⊢
    field_simp
    ring
  rw [he]
  exact ⟨fun h => le_of_not_gt fun h' => (mul_pos hp h').not_ge h,
    fun h => mul_nonpos_of_nonneg_of_nonpos hp.le h⟩

theorem signed_congr {F G : Finset (Form Q)} {a b : Form Q} {x y : Q → ℝ}
    {h : List Q} (hn : 0 < (n : ℝ))
    (hg : grid F (n ^ 10) (n ^ 202) ⊆ G)
    (ha : a ∈ F) (hb : b ∈ F) (sa : a.Supported h) (sb : b.Supported h)
    (hs : observe G x h = observe G y h) (l : ℕ) (hl : l ≤ 2 * n ^ 212) :
    a.eval x - (-((n : ℝ)^10) + l * ((n : ℝ)^202)⁻¹) * b.eval x ≤ 0 ↔
      a.eval y - (-((n : ℝ)^10) + l * ((n : ℝ)^202)⁻¹) * b.eval y ≤ 0 := by
  rw [← signed_eval _ _ _ hn l, ← signed_eval _ _ _ hn l]
  have he : n ^ 202 * n ^ 10 = n ^ 212 := (pow_add _ _ _).symm
  exact (sign_congr (hg (cut_mem ha hb (by rw [he]; omega) (by rw [he]; omega)))
    (cut_supported sa sb _ _) hs).2

end RestrictionAudit

namespace InternalPrice.Transcript

variable {Q : Type} [Fintype Q] {n : ℕ} {Ω I K W : Type*}
  {ν : SlabSlack.Law Ω} [Fintype K] [Fintype W] {d : Draw ν I K}
  (P : Transcript d W) (θ : Ω → ℝ) (s : Budget.Scale)
  (hn : s.n = n) {c : ℝ} (hc : c ≤ s.p 32001000)
  (F G : Finset (Form Q)) (hg : grid F (n ^ 10) (n ^ 202) ⊆ G)
  (x : Ω → Q → ℝ) (h : W → List Q) (a : Ω → W → I → Form Q)

include hg in
theorem shows_word (b : Ω → W → Form Q)
    (hp : ∀ o ∈ ν.support, ∀ w, 0 < (P.law o).p w →
      b o w ∈ F ∧ (b o w).Supported (h w) ∧ (b o w).eval (x o) = θ o ∧
      ∀ i, a o w i ∈ F ∧ (a o w i).Supported (h w) ∧ (a o w i).eval (x o) = d.price o (P.index w) i)
    (hs : ∀ o ∈ ν.support, ∀ u ∈ ν.support, ∀ w,
      0 < (P.law o).p w → 0 < (P.law u).p w →
      observe G (x o) (h w) = observe G (x u) (h w) ∧ a o w = a u w ∧ b o w = b u w) :
    P.Shows θ (Rates.priceGrid s hn hc) := by
  intro o ho u hu w h₁ h₂ i l hl
  obtain ⟨hs',ha,hb⟩ := hs o ho u hu w h₁ h₂
  obtain ⟨hm,hsb,he,hp'⟩ := hp o ho w h₁
  obtain ⟨hi,hsi,hval⟩ := hp' i
  have he' := hp u hu w h₂
  rw [← ha, ← hb] at he'
  have hn' : 0 < (n : ℝ) := hn ▸ zero_lt_one.trans_le s.one_le
  have ht := RestrictionAudit.signed_congr hn' hg hi hm hsi hsb hs' l hl
  rw [hval, he, he'.2.2.1, (he'.2.2.2 i).2.2] at ht
  exact ht

include hg in
theorem shows_paid (b : Form Q) (hb : b ∈ F) (he : ∀ o ∈ ν.support, b.eval (x o) = θ o)
    (hp : ∀ o ∈ ν.support, ∀ w, 0 < (P.law o).p w → b.Supported (h w) ∧
      ∀ i, a o w i ∈ F ∧ (a o w i).Supported (h w) ∧ (a o w i).eval (x o) = d.price o (P.index w) i)
    (hs : ∀ o ∈ ν.support, ∀ u ∈ ν.support, ∀ w,
      0 < (P.law o).p w → 0 < (P.law u).p w →
      observe G (x o) (h w) = observe G (x u) (h w) ∧ a o w = a u w) :
    P.Shows θ (Rates.priceGrid s hn hc) := by
  apply P.shows_word θ s hn hc F G hg x h a (fun _ _ => b)
  · intro o ho w hw
    exact ⟨hb,(hp o ho w hw).1,he o ho,(hp o ho w hw).2⟩
  · intro o ho u hu w hw hv
    exact ⟨(hs o ho u hu w hw hv).1,(hs o ho u hu w hw hv).2,rfl⟩

end InternalPrice.Transcript

end
end SFM
