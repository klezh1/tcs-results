module
public import SFM.EpochCountsInstall
public import SFM.FilterWatchClock

/-!
# Counting actual reset events

End a watch when it triggers or when the persistent membership tables
change. The watches are disjoint, so one newly inserted label or
support membership cannot explain two resets. We count all watches,
including those before the final failed check.
-/

@[expose] public section
namespace SFM.EpochCounts
open Finset Movement Resample Information Ticks Ticks.History Budget
open scoped Classical
noncomputable section

variable {Ω T W α R : Type*} [Fintype W]

theorem events_card (P : W → Ω → Prop) (a : Ω) :
    events P a = ((univ.filter fun w => P w a).card : ℝ) := by
  unfold events flag
  rw [sum_boole]

theorem events_cover (P Q R : W → Ω → Prop) (a : Ω) (h : ∀ w, P w a → Q w a ∨ R w a) :
    events P a ≤ events Q a + events R a := by
  rw [events_card,events_card,events_card,← Nat.cast_add,Nat.cast_le]
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro w hw
  simp only [mem_filter,mem_union,mem_univ,true_and] at hw ⊢
  exact h w hw

theorem events_many (P : W → Ω → Prop) (S : Finset R) (Q : R → W → Ω → Prop)
    (a : Ω) (h : ∀ w, P w a → ∃ j ∈ S, Q j w a) :
    events P a ≤ ∑ j ∈ S, events (Q j) a := by
  simp only [events_card, ← Nat.cast_sum, Nat.cast_le]
  refine (card_le_card ?_).trans card_biUnion_le
  intro w hw
  obtain ⟨j,hj,hj'⟩ := h w (mem_filter.mp hw).2
  exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,hj'⟩⟩

variable [Fintype Ω] {H : History Ω T} {N : ℕ} {u v : W → Stop H}

/-- For an arbitrary monotone table, every change on a disjoint watch
consumes a different entry. -/
theorem table_entries (hv : InformationCost.Intervals N u v)
    (P : W → Ω → Prop) (a : Ω) (S : Finset α) (B : α → ℕ → Prop)
    (hg : ∀ z t t', t ≤ t' → B z t → B z t')
    (h : ∀ w, P w a → ∃ z ∈ S, ¬ B z ((u w).time a) ∧ B z ((v w).time a)) :
    events P a ≤ S.card := by
  rw [events_card, Nat.cast_le]
  let U := univ.filter fun w => P w a
  have h₀ (i : U) := h i.val (mem_filter.mp i.property).2
  choose f hf hn hp using h₀
  have hi : Function.Injective (fun i : U => (⟨f i,hf i⟩ : S)) := by
    intro i j he
    have he' : f i = f j := congrArg Subtype.val he
    apply Subtype.ext
    have h₁ : (u i).time a < (v j).time a := lt_of_not_ge fun h =>
      hn i (hg _ _ _ h (by rw [he']; exact hp j))
    have h₂ : (u j).time a < (v i).time a := lt_of_not_ge fun h =>
      hn j (hg _ _ _ h (by rw [← he']; exact hp i))
    have h₃ : (u i).time a < (v i).time a := lt_of_not_ge fun h =>
      hn i (hg _ _ _ h (hp i))
    have h₄ : (u j).time a < (v j).time a := lt_of_not_ge fun h =>
      hn j (hg _ _ _ h (hp j))
    exact hv.disjoint (max ((u i).time a) ((u j).time a)) a i j
      ⟨le_max_left _ _,max_lt h₃ h₂⟩ ⟨le_max_right _ _,max_lt h₁ h₄⟩
  exact card_le_card_of_injective hi

variable {L E J I Z : Type*} [Fintype L] [Fintype R] [Fintype E] [Fintype J] [Fintype I]
  {n C : ℕ} {s : Scale} {X : L → Ω → Bool} {r : R → ℝ}
  {M : Levels s H X E N n r}

namespace Marks
variable {loss : E → Ω → Prop} (A : Marks M loss J I Z)
  (u v : W → Stop H) (birth : W → Ω → ℕ)

/-- The record uses birth-tagged labels so previous epochs remain
chargeable after a restart. -/
def NewMark (mark : Ω → ℕ → Finset (ℕ × L)) (w : W) (a : Ω) :=
  ∃ z, z ∉ mark a ((u w).time a) ∧ z ∈ mark a ((v w).time a)

def NewMember (M : Levels s H X E N n r) (k : R) (w : W) (a : Ω) :=
  ∃ i, i ∉ Levels.growing M k a (birth w a) ((u w).time a) ∧
       i ∈ Levels.growing M k a (birth w a) ((v w).time a)

omit [Fintype E] [Fintype J] [Fintype I] in
theorem new_high (hv : InformationCost.Intervals N u v)
    (a : Ω) : events (fun w b => ∃ k, s.p (-960000) < r k ∧
      NewMember u v birth M k w b) a ≤ Levels.high M a := by
  unfold Levels.high
  refine (events_many _ _ (NewMember u v birth M) a ?_).trans
    (sum_le_sum fun k _ => ?_)
  · intro w hw
    obtain ⟨k,hk,hk'⟩ := hw
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,hk'⟩
  · apply table_entries hv _ _ (Levels.support M k a)
      (fun z t => z.2 ∈ Levels.growing M k a z.1 t)
      (fun z _ _ h hi => Levels.grows M k a z.1 h hi)
    intro w hw
    obtain ⟨i,hi,hi'⟩ := hw
    exact ⟨(birth w a,i),Levels.tagged M hi',hi,hi'⟩

theorem reset_path (hv : InformationCost.Intervals N u v)
    (reset trigger : W → Ω → Prop) (mark : Ω → ℕ → Finset (ℕ × L))
    (a : Ω) (hg : Monotone (mark a)) (hm : mark a N ⊆ A.labels a)
    (hr : ∀ w, reset w a → NewMark u v mark w a ∨
      (∃ k, s.p (-960000) < r k ∧ NewMember u v birth M k w a) ∨ trigger w a) :
    events reset a ≤ (A.labels a).card + Levels.high M a + events trigger a := by
  have h₁ := events_cover reset (NewMark u v mark)
    (fun w b => (∃ k, s.p (-960000) < r k ∧ NewMember u v birth M k w b) ∨ trigger w b) a hr
  rw [add_assoc]
  refine h₁.trans (add_le_add ?_ ((events_cover _ _ trigger a fun _ h => h).trans
    (add_le_add (new_high (M := M) u v birth hv a) le_rfl)))
  apply table_entries hv _ _ _ (fun z t => z ∈ mark a t) (fun _ _ _ h hi => hg h hi)
  intro w hw
  obtain ⟨z,hz,hz'⟩ := hw
  exact ⟨z,hm (hg (hv.last w a) hz'),hz,hz'⟩

/-- After epoch feedback, the same deletion record is used to bound
journey costs and resets. Every reset is classified locally by its
watch endpoints. -/
theorem actual_resets (erase : E → Ω → Option ℕ)
    (A : Marks M (fun e a => erase e a ≠ none) J I Z)
    (hs : Sizes s n L R) (hJ : (Fintype.card J : ℝ) ≤ s.p 1000) (hc : A.Covered)
    (start : E → Ω → Prop)
    (cycle : Feedback s (∑ e,prob H.μ.p (start e)) (Journal.erasureMass H erase))
    (F : InformationCost.Bounds s L n C (InformationCost.horizon L N))
    (hv : InformationCost.Intervals N u v)
    (reset : W → Ω → Prop) (mark : Ω → ℕ → Finset (ℕ × L))
    (hg : ∀ a, 0 < H.μ.p a → Monotone (mark a) ∧ mark a N ⊆ A.labels a)
    (hr : ∀ w a, 0 < H.μ.p a → reset w a → NewMark u v mark w a ∨
      (∃ k, s.p (-960000) < r k ∧ NewMember u v birth M k w a) ∨
      (FilterTrigger.Ready erase u birth X s w a ∧
       FilterTrigger.Changed erase u v birth X s w a)) :
    avg H.μ (events reset) ≤ s.p 34624000 := by
  let trigger := fun w a => FilterTrigger.Ready erase u birth X s w a ∧
    FilterTrigger.Changed erase u v birth X s w a
  apply A.resets hs hJ hc start cycle trigger
    (FilterTrigger.from_history erase u v birth X F hv trigger (fun _ _ _ h => h))
  intro a ha
  exact A.reset_path u v birth hv reset trigger mark a (hg a ha).1 (hg a ha).2
    (fun w => hr w a ha)

end Marks
end
end SFM.EpochCounts
