module
public import SFM.EpochCountsCrossings

/-!
# Tracking zero classes without enumerating their changes

Equality on the retained positive support can only persist as evidence
arrives and further rows are excluded. The relation of ever having
become equal on this support is therefore an equivalence relation,
separately for each epoch. It includes marks incurred on the visit
where a proposed enlargement exceeds the cap.
-/

@[expose] public section
namespace SFM.EpochCounts.Marking.Program
open Finset Movement Resample Information Ticks Ticks.History Budget
open scoped Classical
noncomputable section

variable {Ω T L E : Type*} [Fintype Ω] {H : History Ω T} {N : ℕ}
   {U : Schedule H L E N} (P : Program U) (X : L → Ω → Bool)

def same (e : E) (t : ℕ) (a : Ω) (i j : L) :=
  ∀ x, 0 < H.μ.p x → H.info t x = H.info t a → kept P.erase e t x → X i x = X j x

theorem same_iff {e : E} {t : ℕ} {a : Ω} (ha : 0 < H.μ.p a) (i j : L) :
    P.same X e t a i j ↔ (P.row X e t a).joint i j = 0 := by
  change _ ↔ gap _ _ _ _ = 0
  rw [gap_eq]
  constructor
  · intro h
    apply sum_eq_zero
    intro x _
    rcases (H.μ.nonneg x).eq_or_lt with hx|hx
    · simp [kernel,← hx]
    by_cases he : H.info t x = H.info t a
    · by_cases hk : kept P.erase e t x
      · simp [flag,h x hx he hk]
      · simp [flag,hk]
    · simp [kernel,he]
  · intro h x hx he hk
    by_contra hn
    have hh := (sum_eq_zero_iff_of_nonneg (fun y _ => mul_nonneg
      (kernel_nonneg H.μ (H.info t) a y) (show 0 ≤ flag
      (fun y => kept P.erase e t y ∧ X i y ≠ X j y) y by unfold flag; split <;> simp))).mp h
      x (mem_univ _)
    rw [kernel,ite_eq_left he,flag,ite_eq_left (And.intro hk hn),mul_one] at hh
    exact (div_pos hx (mass_pos _ _ ha)).ne' hh

theorem later {e : E} {t u : ℕ} {a : Ω} {i j : L}
    (h : P.same X e t a i j) (htu : t ≤ u) : P.same X e u a i j :=
  fun x hx he hk => h x hx (H.earlier htu he) (nested htu hk)

def related (a : Ω) (x y : ℕ × L) :=
  x = y ∨ ∃ e t, P.awake e t a ∧ (U.born e).time a < t ∧
    x.1 = (U.born e).time a ∧ y.1 = (U.born e).time a ∧
    x.2 ∈ U.active e a ∧ y.2 ∈ U.active e a ∧ P.same X e t a x.2 y.2

theorem reverse {a : Ω} {x y : ℕ × L} (h : P.related X a x y) : P.related X a y x := by
  rcases h with rfl | ⟨e,t,hp,ht,hx,hy,hi,hj,hh⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨e,t,hp,ht,hy,hx,hj,hi,fun i h₁ h₂ h₃ => (hh i h₁ h₂ h₃).symm⟩

theorem together {a : Ω} {x y z : ℕ × L}
    (h : P.related X a x y) (h' : P.related X a y z) : P.related X a x z := by
  rcases h with rfl | ⟨e,t,hp,ht,hx,hy,hi,hj₀,hh⟩
  · exact h'
  rcases h' with rfl | ⟨f,u,hq,hu,hy',hz,_,hj,hj'⟩
  · exact Or.inr ⟨e,t,hp,ht,hx,hy,hi,hj₀,hh⟩
  have he := U.intervals.disjoint y.1 a e f
    ⟨hy.ge,hy.trans_lt (ht.trans_le (P.when_on _ _ _ hp).2)⟩
    ⟨hy'.ge,hy'.trans_lt (hu.trans_le (P.when_on _ _ _ hq).2)⟩
  subst f
  have hm : P.awake e (max t u) a := by
    rcases le_total t u with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  refine Or.inr ⟨e,max t u,hm,ht.trans_le (le_max_left _ _),hx,hz,hi,hj,?_⟩
  exact fun w hw he hg => (P.later X hh (le_max_left _ _) w hw he hg).trans
    (P.later X hj' (le_max_right _ _) w hw he hg)

def classAt (a : Ω) (x : ℕ × L) :=
  Classical.choose (show ∃ y, P.related X a x y from ⟨x,Or.inl rfl⟩)

theorem class_iff {a : Ω} {x y : ℕ × L} :
    P.classAt X a x = P.classAt X a y ↔ P.related X a x y := by
  have hx (x : ℕ × L) : P.related X a x (P.classAt X a x) :=
    Classical.choose_spec (show ∃ y, P.related X a x y from ⟨x,Or.inl rfl⟩)
  constructor
  · intro h
    exact P.together X (hx x) (P.reverse X (h.symm ▸ hx y))
  · intro h
    have hh : P.related X a x = P.related X a y := funext fun _ => propext
      ⟨P.together X (P.reverse X h),P.together X h⟩
    unfold classAt
    congr 1

variable [Fintype L]

def zeros (a : Ω) :=
  ((range (N+1)) ×ˢ (univ : Finset L)).filter fun x => ∃ y, x ≠ y ∧ P.related X a x y

theorem zero_mark {a : Ω} (ha : 0 < H.μ.p a) {e : E} {t : ℕ} {i j : L}
    (hp : P.awake e t a) (ht : (U.born e).time a < t)
    (hi : i ∈ U.active e a) (hj : j ∈ U.active e a) (hne : i ≠ j)
    (hh : (P.row X e t a).joint i j = 0) :
    ((U.born e).time a,i) ∈ P.zeros X a := by
  have hn := (U.intervals.order e a).trans (U.intervals.last e a)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hn),mem_univ _⟩,
    ((U.born e).time a,j),fun h => hne (congrArg Prod.snd h),
    Or.inr ⟨e,t,hp,ht,rfl,rfl,hi,hj,(P.same_iff X ha i j).mpr hh⟩⟩

end
end SFM.EpochCounts.Marking.Program
