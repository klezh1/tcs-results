module

public import Sketch.Potential

/-!
In each pass one may choose the better of two branches using only the
prices already seen. All tentative vectors are recorded. A pass covers at
least a 1/(3 * 2^J) fraction of any given target family.
-/

@[expose] public section
namespace Sketch
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} (p : Params) (f : Fee ι)

def reward (C : Finset (Vec ι)) (S : Finset ι) : ℚ :=
  if Covers f p.K p.T C S then p.cap else 0

private theorem reward_mono (C : Finset (Vec ι)) (b : Vec ι) (S : Finset ι) :
    reward p f C S ≤ reward p f (insert b C) S := by
  unfold reward
  split
  next h =>
    have h' : Covers f p.K p.T (insert b C) S := by
      rcases h with h|⟨a,ha,hv⟩
      · exact .inl h
      · exact .inr ⟨a,mem_insert_of_mem ha,hv⟩
    rw [ite_eq_left h']
  next =>
    split
    · exact p.cap_pos.le
    · exact le_rfl

theorem pass_cont (R A : Finset ι) (a : Vec ι) (ℓ w : Weight ι)
    (U : Family ι) (pr : Prefix f R A a ℓ U) (h : Bounded p U a w) :
    ∃ C : Finset (Vec ι), C.card ≤ R.card ∧ (∀ b ∈ C, Valid f b) ∧
      (∑ S ∈ U, pot p R a ℓ w S) ≤ ∑ S ∈ U, reward p f C S := by
  induction R using Finset.strongInductionOn generalizing A a ℓ w U with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with hR | ⟨i,hi⟩
    · subst R
      refine ⟨∅,le_rfl,by simp, sum_le_sum ?_⟩
      intro S hS
      by_cases hp : 0 < pot p ∅ a ℓ w S
      · have hc : Covers f p.K p.T ∅ S := .inl (h.terminal pr S hS hp)
        rw [reward, ite_eq_left hc]
        exact h.cap pr S hS
      · exact (le_of_not_gt hp).trans (by unfold reward; split; exact p.cap_pos.le; exact le_rfl)
    let u := gain f A i
    let b := inc a i u
    let test := fun S => price b S ≤ p.T
    let W := U.filter test
    have hw : W ⊆ U := filter_subset _ _
    have hm : ∀ S ∈ W, price b S ≤ p.T := fun _ hs => (mem_filter.mp hs).2
    have hu : 0 ≤ u := gain_nn f A i
    have hsm := ih (R.erase i) (erase_ssubset hi)
    have child :
        ∃ C : Finset (Vec ι), C.card ≤ (R.erase i).card ∧ (∀ c ∈ C, Valid f c) ∧
        (∑ S ∈ W, pot p R a ℓ w S) ≤ ∑ S ∈ W, reward p f C S := by
      rcases h.next hi hu ℓ hw with hy | hn
      · obtain ⟨C,hsize,hgood,hpot⟩ := hsm (insert i A) b (paidYes ℓ u)
          (takeW p w i u) W (pr.take hi hw) (h.take hu hw hm)
        exact ⟨C,hsize,hgood,hy.trans hpot⟩
      · obtain ⟨C,hsize,hgood,hpot⟩ := hsm A a (paidNo ℓ i u)
          (skipW p w i u) W (pr.skip hw) (h.skip hw i u)
        exact ⟨C,hsize,hgood,hn.trans hpot⟩
    obtain ⟨C,hsize,hgood,hpot⟩ := child
    refine ⟨insert b C, ?_, ?_, ?_⟩
    · exact (card_insert_le b C).trans ((Nat.add_le_add_right hsize 1).trans_eq
        (card_erase_add_one hi))
    · intro c hc
      rcases mem_insert.mp hc with he | he
      · subst c
        exact pr.offer i
      · exact hgood c he
    · rw [← sum_filter_add_sum_filter_not U test (pot p R a ℓ w),
          ← sum_filter_add_sum_filter_not U test (reward p f (insert b C))]
      refine add_le_add (hpot.trans (sum_le_sum (fun S _ => reward_mono p f C b S))) ?_
      apply sum_le_sum
      intro S hs
      obtain ⟨hs,hf⟩ := mem_filter.mp hs
      have hc : Covers f p.K p.T (insert b C) S :=
        .inr ⟨b,mem_insert_self _ _, lt_of_not_ge hf⟩
      rw [reward, ite_eq_left hc]
      exact h.cap pr S hs

theorem one_pass (V : Finset ι) (hn : (V.card : ℚ) ≤ p.K * p.K * p.J)
    (U : Family ι) (hU : U ⊆ V.powerset) :
    ∃ C : Finset (Vec ι), C.card ≤ V.card ∧ (∀ a ∈ C, Valid f a) ∧
      (U.card : ℚ) ≤ 3 * (2:ℚ)^p.J * (U.filter (Covers f p.K p.T C)).card := by
  have hinit : Bounded p U (0 : Vec ι) (fun _ => 1) := by
    intro S _
    have hz : price (0 : Vec ι) S = 0 := by simp [price]
    rw [hz]
    exact ⟨p.hT.le, zero_le_one, 0, by simp, by simp⟩
  obtain ⟨C,hsize,hgood,hpot⟩ :=
    pass_cont p f V ∅ 0 (fun _ => 0) (fun _ => 1) U (prefix_empty f V U hU) hinit
  refine ⟨C,hsize,hgood,?_⟩
  have hstep : V.card * p.step ≤ p.mass := by
    calc
      _ ≤ p.K * p.K * p.J * p.step := mul_le_mul_of_nonneg_right hn p.step_pos.le
      _ = p.mass := by
        have hk := p.Kpos
        have hj := p.Jpos
        unfold Params.mass Params.step
        field_simp
  have hl : (∑ _S ∈ U, p.mass) ≤ ∑ S ∈ U, pot p V 0 (fun _ => 0) (fun _ => 1) S := by
    apply sum_le_sum
    intro S _
    simp [pot, credit, price]
    linarith
  have hr : (∑ S ∈ U, reward p f C S) =
      ∑ _S ∈ U.filter (Covers f p.K p.T C), p.cap := by
    rw [sum_filter]
    rfl
  have ht := (hl.trans hpot).trans_eq hr
  simp only [sum_const, nsmul_eq_mul, Params.cap] at ht
  apply le_of_mul_le_mul_right _ p.mass_pos
  linarith

end
end Sketch
