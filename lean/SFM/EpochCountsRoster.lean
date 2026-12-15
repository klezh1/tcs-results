module
public import SFM.EpochCountsRows

/-!
# Restricting the matching calendar to the birth representatives

The information budgets run on all the original labels. Distinct
representatives at a live visit embed in that fixed set. The dense
population for the local birth geometry counts precisely the unfixed
representatives, including at a birth with very few free labels.
-/

@[expose] public section
namespace SFM.EpochCounts
open Finset Movement Resample Information Ticks Ticks.History Budget CenterUpdate
open scoped Classical
noncomputable section

variable {Ω T L E α : Type*} [Fintype Ω] {H : History Ω T} {N n : ℕ}
  {U : Schedule H L E N} {X : L → Ω → Bool} {e : E} {a : Ω}

structure Roster (U : Schedule H L E N) (X : L → Ω → Bool) (e : E) (a : Ω) (α : Type*) where
  label : α ↪ L
  lo : α
  hi : α
  low : ∀ x, X (label lo) x = false
  high : ∀ x, X (label hi) x = true
  excluded : ∀ f, label lo ∉ U.active f a
  free : Finset α
  included : ∀ i, i ≠ lo → i ≠ hi → i ∈ free
  active : free.map label = U.active e a

namespace Roster
variable (B : Roster U X e a α) (ha : 0 < H.μ.p a) (s : Scale)

def first : Visit α Ω :=
  ordinary (fun i => X (B.label i)) (U.source e a) (kernel_nonneg _ _ _)
    (kernel_total _ _ ha)

def live (t : ℕ) (G : Ω → Prop)
    (hg : 1/2 ≤ prob (kernel H.μ (H.info t) a) G) : Visit α Ω :=
  ⟨⟨_,kernel_nonneg _ _ _,kernel_total _ _ ha⟩,fun i => X (B.label i),G,hg⟩

theorem first_fixed : (B.first ha).Ends B.lo B.hi := ⟨B.low,B.high⟩
theorem live_fixed {t : ℕ} {G : Ω → Prop}
    (hg : 1/2 ≤ prob (kernel H.μ (H.info t) a) G) :
    (B.live ha t G hg).Ends B.lo B.hi := ⟨B.low,B.high⟩

def initial := Density.birth s (B.first ha) B.free

theorem dense :
    Density.dense s (B.first ha) B.free =
      {x | ∃ W : Finset L, W ⊆ U.active e a ∧ s.p 31680000 ≤ W.card ∧
        ∀ k ∈ W, |x - means X (U.source e a) k| ≤ s.p (-960000)/20} := by
  ext x
  constructor
  · rintro ⟨W,hw,hc,h⟩
    refine ⟨W.map B.label, B.active ▸ map_subset_map.mpr hw,
      by rw [card_map]; exact hc, ?_⟩
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hk
    exact h i hi
  · rintro ⟨W,hw,hc,h⟩
    rw [← B.active] at hw
    obtain ⟨V,hV,rfl⟩ := subset_map_iff.mp hw
    rw [card_map] at hc
    exact ⟨V,hV,hc,fun i hi => h _ (mem_map.mpr ⟨i,hi,rfl⟩)⟩

theorem coeff (i : α) :
    (B.initial ha s).a i = coefficient s X (U.source e a) (U.active e a) (B.label i) := by
  rw [initial,Density.birth,coefficient]
  dsimp only
  rw [B.dense ha s]
  rfl

theorem direct (r : ℝ) (i j : α) :
    (B.initial ha s).direct r i j =
    let q := coefficient s X (U.source e a) (U.active e a)
    let d := gap (fun _ => True) (X (B.label i)) (X (B.label j)) (U.source e a)
    let x := means X (U.source e a)
    birthMetric s (q (B.label i)) (q (B.label j)) d (x (B.label i) - x (B.label j)) + r * d := by
  rw [Coefficients.direct,Coefficients.base,offset_eq,B.coeff ha s,B.coeff ha s]
  rfl

variable [Fintype L] [Fintype E] [Fintype α] {s}
  (D : Grid s n) (hn : s.n = (n:ℝ))

omit [Fintype α] in
theorem fixed_outside (k : D.Radius) (t : ℕ) :
    B.label B.lo ∉ Levels.growing (U.run X D hn) k a ((U.born e).time a) t := by
  intro h
  obtain ⟨l,_,p,hp,_,_,hi⟩ := (Levels.growing_mem _).mp h
  obtain ⟨f,_,_,hl,hr,_⟩ := U.selected s X (r := D.radius l) hp
  apply B.excluded f
  rcases hi with h|h
  · rwa [h]
  · rwa [h]

def stack : Stack D α :=
  Levels.stack (U.run X D hn) a ((U.born e).time a) B.label B.lo (B.fixed_outside D hn)

theorem mem {i : α} {t : ℕ} {k : D.Radius} :
    i ∈ (B.stack D hn).support k t ↔
    B.label i ∈ Levels.growing (U.run X D hn) k a ((U.born e).time a) t :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem size (k : D.Radius) (t : ℕ) :
    (((B.stack D hn).support k t).card : ℝ) ≤
      Levels.atBirth (U.run X D hn) k a ((U.born e).time a) := by
  refine le_trans ?_ (Levels.growing_size (U.run X D hn) k a ((U.born e).time a) t)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn B.label
  · exact fun _ hi => (B.mem D hn).mp hi
  · exact B.label.injective.injOn

theorem over {t : ℕ} (h : ¬ (B.stack D hn).Live t) :
    Levels.over (U.run X D hn) a ((U.born e).time a) := by
  unfold Stack.Live at h
  push Not at h
  obtain ⟨k,hk⟩ := h
  exact ⟨k,hk.trans_le (mul_le_mul_of_nonneg_left (B.size D hn k t)
    (mul_nonneg (s.nn _) (sq_nonneg _)))⟩

theorem clear {t : ℕ} {G : Ω → Prop} (hg : 1/2 ≤ prob (kernel H.μ (H.info t) a) G)
    (h : U.available t a e)
    (hd : ∀ i j, i ≠ j → s.p (-32000032) ≤ (B.first ha).d i j) :
    (B.stack D hn).Clear t (B.initial ha s) (B.live ha t G hg) B.lo B.hi := by
  intro k i hi j hj hi₀ hi₁ hj₀ hj₁
  by_cases he : i = j
  · rw [he,sub_self,abs_zero,Grid.radius,((B.initial ha s).direct_pseudo (D.positive k.val).le).self,
      mul_zero]
  have h₁ : B.label i ∈ U.active e a := B.active ▸ mem_map.mpr ⟨_,B.included i hi₀ hi₁,rfl⟩
  have h₂ : B.label j ∈ U.active e a := B.active ▸ mem_map.mpr ⟨_,B.included j hj₀ hj₁,rfl⟩
  by_contra! hq
  rw [B.direct ha s,sub_sub_sub_comm] at hq
  have hf : U.fails s X (D.radius k) t a e (B.label i,B.label j) := ⟨hd _ _ he,hq⟩
  rcases U.covered X D hn h k h₁ h₂ hf with hx|hx
  · exact hi ((B.mem D hn).mpr hx)
  · exact hj ((B.mem D hn).mpr hx)

end Roster
end
end SFM.EpochCounts
