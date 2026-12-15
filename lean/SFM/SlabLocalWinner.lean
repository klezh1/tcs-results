module

public import SFM.SlabLocalPairPlan
public import SFM.SlabLocalCharge

/-!
# A paid decision tree for the winning slab pair

All tests are on addresses already paid or on addresses purchased by
this tree. The initial observations, the designated minimizer and any
advice about the hidden row are unnecessary. One common list works
simultaneously on every row and every history.
-/

@[expose] public section
namespace SFM.SlabLocal

open Finset Kernels Transfer FiniteMenu Slab
open scoped Classical
noncomputable section

variable {Q O I α ι σ β : Type} [Fintype Q]

theorem greatest [Fintype I] [Nonempty I] (x : O → Q → ℝ) (q : Q)
    (p : I → Form Q) :
    CanRead x 1 (fun _ h => ∀ i, (p i).Supported h)
      (fun o _ j => ∀ i, (p i).eval (x o) ≤ (p j).eval (x o)) := by
  let a (e : I × I) := (p e.1).combine (p e.2) 1 (-1)
  refine ⟨listForms a, fun F hF => ?_⟩
  let ok (v : Menu.Signs ↥F) (j : I) := ∀ i, (v ⟨_, hF (mem_listForms a (j,i))⟩).1 = true
  let pick (v : Menu.Signs ↥F) :=
    if h : ∃ j, ok v j then h.choose else Classical.arbitrary I
  refine ⟨.query q (fun v => .output (pick v)), fun o h ho => ?_⟩
  let v := observe F (x o) (q :: h)
  have hs (i : I) : (p i).Supported (q :: h) :=
    support_mono (ho i) (fun _ ht => List.mem_cons_of_mem _ ht)
  have he (j : I) : ok v j ↔ ∀ i, (p i).eval (x o) ≤ (p j).eval (x o) := by
    apply forall_congr'
    intro i
    have hp : (a (j,i)).Supported (q :: h) := Form.combine_supported (hs j) (hs i) _ _
    rw [show v _ = _ from observe_form (hF (mem_listForms a (j,i))) hp (x o)]
    simp only [a, Form.eval_combine, Rat.cast_neg, Rat.cast_one, one_mul, neg_one_mul,
      decide_eq_true_eq, ← sub_eq_add_neg, sub_nonneg]
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun i => (p i).eval (x o)) univ_nonempty
  have hgood : ∃ j, ok v j := ⟨j, (he j).mpr (fun i => hj i (mem_univ i))⟩
  exact (he (pick v)).mp (by unfold pick; rw [dite_eq_left hgood]; exact hgood.choose_spec)

variable [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι] [LinearOrder β]
  {D : Layout α ι σ} {r : α ↪ β}

/-- The first term buys all canonical prices. The second buys every
directed minimum. One last call collects all signs of the score differences. -/
def work (D : Layout α ι σ) (s : σ) : ℕ :=
  let m := (D.region s).card
  m * (4 * calls m) + ((pairs D s).card * calls m + 1)

theorem choose_pair (x : O → Q → ℝ) (φ : Finset α → Q) (V : O → Visit D r)
    (s : σ) (hne : (pairs D s).Nonempty) :
    CanRead x (work D s) (fun o _ => Realizes φ (x o) (V o))
      (fun o _ (e : pairs D s) => Winner (V o) s e.val.1 e.val.2) := by
  let : Nonempty ↥(pairs D s) := hne.to_subtype
  have hp := (measure_prices x φ V s).strengthen
    (start := fun o _ => Realizes φ (x o) (V o))
    (stop := fun o h c => Realizes φ (x o) (V o) ∧
      ∀ i : D.region s, PricePaid (x o) h (c i) ((V o).b i))
    (fun _ _ he => he) (fun _ _ _ _ ha _ hb => ⟨ha,hb⟩)
  apply hp.bind
  intro c
  apply (measure_pairs x φ V s c).bind
  intro W
  let p (e : pairs D s) := score φ D s c (W e)
  apply (greatest x (φ ∅) p).strengthen (fun _ _ h e => (h e).1)
  intro o h l j hs _ hj
  refine ⟨j.property, fun e he => ?_⟩
  rw [← (hs ⟨e,he⟩).2, ← (hs j).2]
  exact hj ⟨e,he⟩

theorem work_bound (D : Layout α ι σ) (s : σ) {k : ℝ}
    (hk : 1024 ≤ k) (hm : ((D.region s).card : ℝ) ≤ 2 * k) :
    (work D s : ℝ) ≤ k ^ 6 := by
  let m := (D.region s).card
  have hpair : ((pairs D s).card : ℝ) ≤ (m : ℝ) ^ 2 := by
    have h : (pairs D s).card ≤ m ^ 2 := by
      apply (card_le_univ _).trans
      rw [Fintype.card_prod, Fintype.card_coe, sq]
    exact_mod_cast h
  have h1 : 1 ≤ k := by linarith
  have h0 : 0 ≤ k := by linarith
  have h2 : 1 ≤ k ^ 2 := one_le_pow₀ h1
  have h3 : 1 ≤ k ^ 3 := one_le_pow₀ h1
  have h5 : 1 ≤ k ^ 5 := one_le_pow₀ h1
  change (m : ℝ) ≤ _ at hm
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2
  have ha : (4 * (m : ℝ) + (pairs D s).card) ≤ 12 * k ^ 2 := by
    nlinarith only [hm, hh, hpair, mul_le_mul_of_nonneg_right h1 h0]
  have hc : (calls m : ℝ) ≤ 17 * k ^ 3 := by
    unfold calls
    push_cast
    have hm' : (m : ℝ) + 1 ≤ 3 * k := by linarith only [h1,hm]
    have hh' : (m : ℝ) ^ 2 + 1 ≤ 5 * k ^ 2 := by linarith only [h2,hh]
    linarith only [mul_le_mul hm' hh' (by positivity) (by positivity), h3]
  have h := mul_le_mul ha hc (Nat.cast_nonneg _) (by positivity)
  change ((m * (4 * calls m) + ((pairs D s).card * calls m + 1) : ℕ) : ℝ) ≤ _
  push_cast
  linarith only [h, h5, mul_le_mul_of_nonneg_right hk (show 0 ≤ k ^ 5 by positivity)]

def allowance (s : Budget.Scale) := ⌊s.p 192000⌋₊

theorem allowance_le (s : Budget.Scale) : (allowance s : ℝ) ≤ s.p 192000 :=
  Nat.floor_le (s.nn _)

theorem work_le (s : Budget.Scale) (D : Layout α ι σ) (z : σ) (hs : 1024 ≤ s.p 1)
    (hm : ((D.region z).card : ℝ) ≤ 2 * s.p 32000) :
    work D z ≤ allowance s := by
  have h := work_bound D z (hs.trans (s.mono (by decide : (1 : ℤ) ≤ 32000))) hm
  apply Nat.le_floor
  refine h.trans_eq ?_
  rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ, pow_one,
    s.mul, s.mul, s.mul, s.mul, s.mul]
  rfl

end
end SFM.SlabLocal
