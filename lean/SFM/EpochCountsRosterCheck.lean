module
public import SFM.EpochCountsRoster
public import SFM.EpochCountsStarts

/-!
# Local checks and their consequences at the roster

Every attempted visit either supplies the ordinary center hypotheses
or has an identifiable expiration witness. A rejection at the end of
the epoch is charged to the final loss even when the retained event is
specified on that one final posterior only.
-/

@[expose] public section
namespace SFM.EpochCounts.Roster
open Finset Movement Resample Information Ticks Ticks.History Budget CenterUpdate
open scoped Classical
noncomputable section

variable {Ω T L E α : Type*} [Fintype Ω] {H : History Ω T} {N n : ℕ}
  {U : Schedule H L E N} {X : L → Ω → Bool} {e : E} {a : Ω}
  (B : Roster U X e a α) (ha : 0 < H.μ.p a) {s : Scale}
  (D : Grid s n) (hn : s.n = (n:ℝ))

def Separated (s : Scale) :=
  ∀ i j, i ≠ j → s.p (-32000032) ≤ (B.first ha).d i j

variable {t : ℕ} {G : Ω → Prop}

theorem retained (s : Scale)
    (hr : 1 - prob (kernel H.μ (H.info t) a) G ≤ s.p (-31360000)) :
    1/2 ≤ prob (kernel H.μ (H.info t) a) G := by
  linarith only [hr,s.small (show (-31360000:ℤ) < 0 by decide)]

include hn in
theorem relative (hd : B.Separated ha s) (ht : t = (U.finish e).time a)
    (hg : 1/2 ≤ prob (kernel H.μ (H.info t) a) G)
    (h : ¬ (B.first ha).Fresh (B.live ha t G hg) (s.p (-4))) :
    InformationCost.Moved s X (U.born e) (U.finish e) a := by
  unfold Visit.Fresh at h
  push Not at h
  obtain ⟨i,j,h⟩ := h
  have hi : i ≠ j := by
    rintro rfl
    rw [(B.first ha).d_pseudo.self,(B.live ha t G hg).d_pseudo.self,
      mul_zero,sub_zero,abs_zero] at h
    exact lt_irrefl _ h
  have hh : 1/s.n^3 ≤ (B.first ha).d i j := (Schedule.lower s (n := n) hn).trans'
    (by rw [hn]) |>.trans (hd _ _ hi)
  refine ⟨B.label i,B.label j,?_⟩
  rw [(U.finish e).row,← ht]
  have hg₀ : (B.first ha).d i j =
      prob (kernel H.μ (U.born e).view a) (fun x => X (B.label i) x ≠ X (B.label j) x) := by
    simp only [Visit.d,first,ordinary,Schedule.source,gap_eq,true_and]
  have hg₁ : (B.live ha t G hg).d i j =
      prob (kernel H.μ (H.info t) a) (fun x => X (B.label i) x ≠ X (B.label j) x) := by
    simp only [Visit.d,live,gap_eq,true_and]
  rw [← hg₀,← hg₁]
  exact ⟨hh,h.le⟩

include ha in
theorem rejection (loss : E → Ω → Prop) (ht : t = (U.finish e).time a)
    (hr : ¬ 1 - prob (kernel H.μ (H.info t) a) G ≤ s.p (-31360000))
    (hl : ∀ x, 0 < kernel H.μ (H.info t) a x → ¬G x → loss e x) :
    cap s U.finish loss e a := by
  rw [cap,(U.finish e).row,← ht]
  refine (lt_of_not_ge hr).le.trans ?_
  rw [sub_le_iff_le_add,← kernel_total H.μ (H.info t) ha,prob,prob,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rcases (kernel_nonneg H.μ (H.info t) a x).eq_or_lt with h|h
  · simp [← h]
  by_cases hg : G x
  · simp only [flag,ite_eq_left hg,mul_one]
    exact le_add_of_nonneg_left (mul_nonneg h.le (by split <;> norm_num))
  · simp [flag,hg,hl x h hg]

variable [Fintype L] [Fintype E] [Fintype α]

theorem at_birth (hg : 1/2 ≤ prob (kernel H.μ (H.info t) a) G)
    (ht : t = (U.born e).time a) :
    (B.stack D hn).Clear t (B.initial ha s) (B.live ha t G hg) B.lo B.hi := by
  intro k i _ j _ _ _ _ _
  have h (x : α) : (B.live ha t G hg).p x = (B.first ha).p x := by
    change bit (X (B.label x)) (kernel H.μ (H.info t) a) = bit _ (U.source e a)
    rw [Schedule.source,(U.born e).row,← ht]
    rfl
  rw [h,h,sub_self,sub_self,sub_zero,abs_zero]
  exact mul_nonneg (s.nn _) (((B.initial ha s).direct_pseudo (D.positive k.val).le).nonneg _ _)

def supports (t : ℕ) :=
  (B.stack D hn).stored (decks D (B.first ha)) t

/-- Ready for the actual update after passing the relative, support and
rejection checks. The boundary visit can be the birth itself. -/
def update (hn' : 2 ≤ n) (hL : Fintype.card L = n+2)
    (hm : (matchingFactor n : ℝ)^4 ≤ s.p 1) (hd : B.Separated ha s)
    (ht : t = (U.born e).time a ∨ U.available t a e)
    (hs : (B.stack D hn).Live t)
    (hr : 1 - prob (kernel H.μ (H.info t) a) G ≤ s.p (-31360000))
    (hf : (B.first ha).Fresh (B.live ha t G (retained s hr)) (s.p (-4))) :
    CenterUpdate.Ready (B.initial ha s) (B.live ha t G (retained s hr))
      (B.supports ha D hn t) (s.p (-3) / 16) := by
  refine (B.stack D hn).for_center t (B.initial ha s) (decks D (B.first ha)) hn' hn
    ((Fintype.card_le_of_injective B.label B.label.injective).trans_eq hL)
    hm hd hs (B.first_fixed ha) (B.live_fixed ha _) hf ?_ hr
  rcases ht with ht|ht
  · exact B.at_birth ha D hn _ ht
  · exact B.clear ha D hn _ ht hd

end
end SFM.EpochCounts.Roster
