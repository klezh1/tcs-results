module
public import SFM.TickMatches
public import SFM.StoppedHuber
public import SFM.Budget

/-!
# Charging support matchings to endpoint-specific stopping times

Each endpoint stops at its own first selection, or at the end of the
epoch if it was not selected. A witness near the two birth means charges
the two endpoint rows of the Huber divergence. The witness itself need
not be matched, and its own stop has no role in either row.
-/

@[expose] public section
namespace SFM.EpochCounts

open Finset Movement Resample Information Ticks Ticks.History
open scoped Classical
noncomputable section

variable {Ω T L E : Type*} [Fintype Ω] {H : History Ω T} {N : ℕ}

/-- The two endpoints of a matched pair have the same first match time.
All other labels may have different stops in that epoch. -/
structure Calendar (H : History Ω T) (L E : Type*) (N : ℕ) where
  birth : E → Stop H
  visit : L → E → Stop H
  order : ∀ i e a, (birth e).time a ≤ (visit i e).time a
  horizon : ∀ i e a, (visit i e).time a ≤ N
  separate : ∀ i, Separate H birth (visit i)

namespace Calendar
variable (C : Calendar H L E N) (X : L → Ω → Bool)

def Sees (a : Ω) (e : E) (p : MatchedPair L) : Prop :=
  (C.birth e).time a = p.birth ∧
  (C.visit p.left e).time a = p.chosen ∧ (C.visit p.right e).time a = p.chosen

def old (e : E) (a : Ω) : L → ℝ := means X (kernel H.μ (C.birth e).view a)
def new (i : L) (e : E) (a : Ω) : L → ℝ := means X (kernel H.μ (C.visit i e).view a)

theorem old_contrast (e : E) (a : Ω) (i j : L) :
    C.old X e a i - C.old X e a j = (H.frame X ((C.birth e).time a) a).b i j := by
  rw [old, (C.birth e).row, H.frame_b]
  rfl

theorem new_contrast (i : L) (e : E) (a : Ω) (j k : L) :
    C.new X i e a j - C.new X i e a k =
      (H.frame X ((C.visit i e).time a) a).b j k := by
  rw [new, (C.visit i e).row, H.frame_b]
  rfl

theorem common {a : Ω} {e : E} {p : MatchedPair L} (hp : C.Sees a e p) :
    C.new X p.left e a = C.new X p.right e a := by
  rw [new, new, (C.visit p.left e).row, (C.visit p.right e).row, hp.2.1, hp.2.2]

variable [Fintype L]

/-- Localized row cost. Its entire second coordinate runs to the time
of the first coordinate's match, even if it was selected earlier. -/
def rowCost (b : ℝ) (i : L) (e : E) (a : Ω) :=
  ∑ k, Movement.excess b (C.new X i e a i - C.new X i e a k)
                       (C.old X e a i - C.old X e a k)

def squareCost (i : L) (e : E) (a : Ω) :=
  (C.new X i e a i - C.old X e a i) ^ 2

theorem row_nn {b : ℝ} (hb : 0 < b) (i : L) (e : E) (a : Ω) :
    0 ≤ C.rowCost X b i e a :=
  sum_nonneg (fun _ _ => Movement.excess_nonneg hb _ _)

/-- A single matched pair pays in its own two rows. -/
theorem dense_payment {a : Ω} {e : E} {p : MatchedPair L} {b m d : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hdb : d ≤ b)
    (hp : C.Sees a e p) {W : Finset L} (hw : Witnesses b (C.old X e a) p.left p.right W)
    (hc : m ≤ W.card)
    (move : d ≤ |(H.frame X p.chosen a).b p.left p.right -
      (H.frame X p.birth a).b p.left p.right|) :
    m * (d ^ 2 / (4 * b)) ≤
      C.rowCost X b p.left e a + C.rowCost X b p.right e a := by
  let x := C.old X e a
  let y := C.new X p.left e a
  let D := (y p.left - y p.right) - (x p.left - x p.right)
  have hD : d ≤ |D| := by
    unfold D y x
    rw [C.new_contrast, C.old_contrast, hp.1, hp.2.1]
    exact move
  let t := d / (2 * b)
  have ht : |t| ≤ 1 / 2 := by
    rw [abs_of_pos (show 0 < t by unfold t; positivity)]
    unfold t
    rw [div_le_iff₀ (by positivity : 0 < 2 * b)]
    linarith
  have ht' : |-t| ≤ 1 / 2 := by rwa [abs_neg]
  have hpmt : d ^ 2 / (4 * b) = t * d - b * t ^ 2 := by
    unfold t
    field_simp
    ring
  let c := fun i k => Movement.excess b (y i - y k) (x i - x k)
  calc
    _ ≤ (W.card : ℝ) * (d ^ 2 / (4 * b)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ ∑ k ∈ W, (c p.left k + c p.right k) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum (fun k hk => ?_)
      obtain ⟨hi, hj⟩ := hw k hk
      rw [hpmt]
      have haux := mul_le_mul_of_nonneg_left hD (show 0 ≤ t by unfold t; positivity)
      unfold c
      rcases le_total 0 D with h | h
      · rw [abs_of_nonneg h] at haux
        unfold D at haux
        linarith only [haux, excess_lower hb hi ht (y p.left - y k),
          excess_lower hb hj ht' (y p.right - y k)]
      · rw [abs_of_nonpos h] at haux
        unfold D at haux
        linarith only [haux, excess_lower hb hi ht' (y p.left - y k),
          excess_lower hb hj ht (y p.right - y k)]
    _ ≤ ∑ k, (c p.left k + c p.right k) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        add_nonneg (Movement.excess_nonneg hb _ _) (Movement.excess_nonneg hb _ _))
    _ = _ := by
      rw [sum_add_distrib, rowCost, rowCost, ← C.common X hp]

omit [Fintype L] in
theorem square_payment {a : Ω} {e : E} {p : MatchedPair L} {d : ℝ}
    (hd : 0 < d) (hp : C.Sees a e p)
    (move : d ≤ |(H.frame X p.chosen a).b p.left p.right -
      (H.frame X p.birth a).b p.left p.right|) :
    d ^ 2 ≤ 2 * (C.squareCost X p.left e a + C.squareCost X p.right e a) := by
  have h := pow_le_pow_left₀ hd.le move 2
  rw [sq_abs, ← hp.1, ← hp.2.1, ← C.new_contrast X, ← C.old_contrast X] at h
  rw [squareCost, squareCost, ← C.common X hp]
  nlinarith only [h, sq_nonneg ((C.new X p.left e a p.left - C.old X e a p.left) +
    (C.new X p.left e a p.right - C.old X e a p.right))]

variable [Fintype E]

theorem total_rows {b : ℝ} (hb : 0 < b) :
    avg H.μ (fun a => ∑ i, ∑ e, C.rowCost X b i e a) ≤ (Fintype.card L : ℝ)^2 := by
  simp only [rowCost, avg_sum]
  refine le_trans (b := ∑ _i : L, ∑ _k : L, (1 : ℝ)) ?_ (by simp [sq])
  refine sum_le_sum (fun i _ => ?_)
  rw [sum_comm]
  exact sum_le_sum (fun k _ => StoppedHuber.disjoint_pair H C.birth (C.visit i)
    N (X i) (X k) hb (C.order i) (C.horizon i) (C.separate i))

theorem total_squares :
    avg H.μ (fun a => ∑ i, ∑ e, C.squareCost X i e a) ≤ (Fintype.card L : ℝ) := by
  simp only [avg_sum]
  refine le_trans (b := ∑ _i : L, (1 : ℝ)) ?_ (by simp)
  refine sum_le_sum (fun i _ => ?_)
  let F := flag (fun a => X i a = true)
  exact StoppedHuber.disjoint_square H C.birth (C.visit i) N F
    (fun _ => by unfold F flag; split <;> simp) (C.order i) (C.horizon i) (C.separate i)

/-- A selected edge is assigned to a paying endpoint. Two different
edges may not charge the same (label, epoch) slot. -/
theorem injection {a : Ω} {S : Finset (MatchedPair L)} (hm : EpochMatching S)
    (f : L → E → ℝ) (hn : ∀ i e, 0 ≤ f i e)
    (pay : ∀ p ∈ S, ∃ e, C.Sees a e p ∧ 1 ≤ f p.left e + f p.right e) :
    (S.card : ℝ) ≤ 2 * ∑ i, ∑ e, f i e := by
  have payment (p : S) : ∃ z : L × E, p.val.endpoint z.1 ∧
      (C.birth z.2).time a = p.val.birth ∧ 1 ≤ 2 * f z.1 z.2 := by
    obtain ⟨e, he, hp⟩ := pay p.val p.property
    rcases le_total (f p.val.left e) (f p.val.right e) with h | h
    · exact ⟨(p.val.right, e), Or.inr rfl, he.1, by dsimp; linarith⟩
    · exact ⟨(p.val.left, e), Or.inl rfl, he.1, by dsimp; linarith⟩
  choose z hz using payment
  have hi : Function.Injective z := by
    intro p q he
    have hp := hz p
    rw [he] at hp
    exact Subtype.ext (hm.matching _ p.property _ q.property
      (hp.2.1.symm.trans (hz q).2.1) _ hp.1 (hz q).1)
  calc
    _ = ∑ _p : S, (1 : ℝ) := by simp
    _ ≤ ∑ k : L × E, 2 * f k.1 k.2 :=
      sum_le_sum_of_injOn z hi.injOn (subset_univ _)
        (fun p _ => (hz p).2.2) (fun k _ _ => mul_nonneg (by norm_num) (hn _ _))
    _ = _ := by rw [← mul_sum, Fintype.sum_prod_type]

end Calendar
end
end SFM.EpochCounts
