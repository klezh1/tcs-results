module

public import SFM.FilterSlotRegion
public import SFM.FilterAccounting
public import SFM.InformationCostBranch

/-!
# Recovering the epoch rejection estimate from actual public sweeps

The input to a sweep is the flag through the current boundary. A new
overflow is registered at the next boundary. Every witness index in
the proof is polynomial in the physical horizon and label count.
-/

@[expose] public section
namespace SFM.FilterSweep
open Finset Movement Resample Information Ticks Budget InformationCost FilterEpoch Timeline
open scoped Classical
noncomputable section

variable {L Ω T α ε : Type} [Fintype L] [Fintype Ω] [Fintype α] [DecidableEq α]
    {n C N : ℕ} {H : History Ω T} {X : L → Ω → Bool}
    {birth : Stop H} {a : Ω} {ha : 0 < H.μ.p a} {s : Scale}
    {erase : ε → Ω → Option ℕ} {e : ε}

/-- The flag of a path cleared by a prior test stays cleared until the
first registered deletion. Both event-based and terminal deletions are
therefore charged at most once per path in this epoch. -/
structure Rules {D : Timeline (branch birth ha) X n}
    (V : Legal D N (fun x => erase e x ≠ none))
    (M : Merges (toCover V) (CrossId L N) s) (initial : Ω → Prop) : Prop where
  keep : D.keep = unremoved erase e
  remove : ∀ x, 0 < (startLaw birth ha).p x → ∀ j, erase e x = some j →
    initial x ∨ (∃ i, M.slot.active i x ∧ M.erased i x) ∨
      ∃ t, t < N ∧ j = t+1 ∧ D.awake t x ∧ ¬within X s (D.frame (t+1) x) x

variable {D : Timeline (branch birth ha) X n}
    {V : Legal D N (fun x => erase e x ≠ none)}
    {M : Merges (toCover V) (CrossId L N) s} {initial : Ω → Prop}

theorem Rules.caused (R : Rules V M initial) :
    Caused (toCover V) M (toRegion V) initial := by
  intro x hx he
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp he
  rcases R.remove x hx j hj with h | ⟨i, h⟩ | ⟨t, ht, rfl, hw, hh⟩
  · exact .inl h
  · exact .inr (.inl ⟨i, mem_univ _, h⟩)
  · apply Or.inr
    apply Or.inr
    apply overflow V s x t ht hw _ hh
    rw [R.keep]
    intro k hk h
    have h₁ := Option.some.inj (hj.symm.trans h)
    omega

/-- All graph selections are constructed by the timeline. The merge
and slab rules may be supplied by their corresponding local routines. -/
def Rules.attempt {f : Ω → Finset α → ℝ} {z : Bool → L}
    {F : Finset (Kernels.Form (Finset α))} {b : ℝ}
    (R : Rules V M initial)
    (passed : ∀ x, 0 < kernel H.μ birth.view a x → ¬FilterBirth.fails H X z s n (birth.time a) x)
    (first : Stop H) (after : ∀ x, birth.time x ≤ first.time x) (last : ∀ x, first.time x ≤ N)
    (test : ∀ x, 0 < kernel H.μ birth.view a x → ∀ hx : 0 < H.μ.p x,
      (∀ y, 0 < kernel H.μ first.view x y → ¬initial y) ∨
        Nonempty (Quiet f X erase F s n N b first x hx initial)) :
    Attempt f X z erase F s n N b e birth a ha where
  passed := passed
  first := first
  after := after
  horizon := last
  initial := initial
  test := test
  covers := Fintype.card (Mark (branch birth ha) X n N)
  additions := Fintype.card (CrossKey L N)
  inserts := Fintype.card (InnerKey L N)
  cover := toCover V
  separate := mark_floor V
  merge := M
  regions := toRegion V
  cause := R.caused

theorem cross_count (hL : Fintype.card L ≤ 2 * n) (ht : N ≤ n^C) (hn : 2 ≤ n) :
    Fintype.card (CrossKey L N) ≤ n^(C+4) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod, pow_add]
  have h : 4 ≤ n^2 := le_trans (by decide) (Nat.pow_le_pow_left hn 2)
  exact Nat.mul_le_mul ht ((Nat.mul_le_mul hL hL).trans
    (by nlinarith only [Nat.mul_le_mul_right (n^2) h]))

theorem mark_count (H : History Ω T) (X : L → Ω → Bool)
    (hL : Fintype.card L ≤ 2*n) (ht : N ≤ n^C) (hn : 2 ≤ n) :
    Fintype.card (Mark H X n N) ≤ n^(C+4) := by
  apply le_trans _ (cross_count hL ht hn)
  rw [Fintype.card_prod, Fintype.card_prod]
  exact Nat.mul_le_mul_left _ (Fintype.card_le_of_injective _ Subtype.val_injective)

theorem inner_count (hL : Fintype.card L ≤ 2*n) (ht : N ≤ n^C) (hn : 2 ≤ n) :
    Fintype.card (InnerKey L N) ≤ n^(C+10) := by
  have hcap : capacity L ≤ 16 * n^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hL)
      ((Nat.log_le_self 2 (Fintype.card L)).trans hL)).trans_eq (by ring)
  have hcap' : capacity L ≤ n^6 := by
    have h : 16 ≤ n^4 := le_trans (by decide) (Nat.pow_le_pow_left hn 4)
    exact hcap.trans ((Nat.mul_le_mul_right _ h).trans_eq (by rw [← pow_add]))
  calc
    _ = Fintype.card (CrossKey L N) * capacity L := by
      simp only [InnerKey, CrossKey, Fintype.card_prod, Fintype.card_fin]
      ring
    _ ≤ n^(C+4) * n^6 := Nat.mul_le_mul (cross_count hL ht hn) hcap'
    _ = _ := by rw [← pow_add]

end
end SFM.FilterSweep
