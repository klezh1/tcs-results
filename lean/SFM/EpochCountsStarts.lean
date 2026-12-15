module
public import SFM.EpochCountsResets
public import SFM.FilterAccounting

/-!
# Accounting for the final visit of every epoch

One epoch can end at the horizon for free. Every earlier epoch either
removes a representative, witnesses a relative change, or breaches a
cap on its own support, marked labels or rejected mass. This proves the
start inequality before using any bound on total rejected mass.
-/

@[expose] public section
namespace SFM.EpochCounts
open Finset Movement Resample Information Ticks Ticks.History Budget
open scoped Classical
noncomputable section

variable {Ω T L R E J I Z : Type*} [Fintype Ω] [Fintype R] [Fintype E] [Fintype I]
  {H : History Ω T} {N n C : ℕ} {s : Scale} {X : L → Ω → Bool}
  {r : R → ℝ} {loss : E → Ω → Prop} {M : Levels s H X E N n r}

/-- Test the final posterior of the same loss recorded in the epoch. -/
def cap (s : Scale) (v : E → Stop H) (loss : E → Ω → Prop) (e : E) (a : Ω) :=
  s.p (-31360000) ≤ prob (kernel H.μ (v e).view a) (loss e)

private theorem same_row (μ : Law Ω) (τ : Ω → T) {a b : Ω} (he : τ a = τ b) :
    kernel μ τ a = kernel μ τ b := by
  funext x
  simp only [kernel,mass,he]

theorem cap_bound (v : E → Stop H) :
    (∑ e, prob H.μ.p (cap s v loss e)) ≤ s.p 31360000 * removed H.μ loss := by
  refine cap_charge H.μ (fun e => (v e).view) _ _ ?_ (fun _ _ _ h => h)
  intro e a b he
  rw [cap,cap,same_row _ _ he]

namespace Marks

variable (u v : E → Stop H) (start : E → Ω → Prop)

/-- A positive run has at most one epoch with a given birth timestamp.
Empty padding slots are excluded. -/
def Distinct (a : Ω) := ∀ e f, start e a → start f a → (u e).time a = (u f).time a → e = f

def Last (e : E) (a : Ω) :=
  start e a ∧ ∀ f, start f a → (u f).time a ≤ (u e).time a

theorem final_one (a : Ω) (hd : Distinct u start a) : events (Last u start) a ≤ 1 := by
  rw [events_card,Nat.cast_le_one]
  refine card_le_one.mpr fun e he f hf => ?_
  obtain ⟨he,he'⟩ := (mem_filter.mp he).2
  obtain ⟨hf,hf'⟩ := (mem_filter.mp hf).2
  exact hd e f he hf (le_antisymm (hf' e he) (he' f hf))

private theorem charge_birth_aux (hv : InformationCost.Intervals N u v)
    (a : Ω) (hd : Distinct u start a) (P : Ω → ℕ → Prop) (Q : E → Ω → Prop)
    (hq : ∀ e, Q e a → start e a ∧ P a ((u e).time a)) :
    events Q a ≤
      ∑ t ∈ range (N+1), flag (fun x => P x t) a := by
  rw [events_card]
  unfold flag
  rw [sum_boole,Nat.cast_le]
  apply card_le_card_of_injOn (fun e => (u e).time a)
  · intro e he
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((hv.order e a).trans (hv.last e a))),
      (hq e (mem_filter.mp he).2).2⟩
  · exact fun e he f hf => hd e f (hq e (mem_filter.mp he).2).1 (hq f (mem_filter.mp hf).2).1

theorem charge_birth (hv : InformationCost.Intervals N u v)
    (a : Ω) (hd : Distinct u start a) (P : Ω → ℕ → Prop) :
    events (fun e x => start e x ∧ P x ((u e).time x)) a ≤
      ∑ t ∈ range (N+1), flag (fun x => P x t) a :=
  charge_birth_aux u v start hv a hd P _ (fun _ h => h)

def Contraction (retired : Ω → ℕ → Finset (Fin n)) (e : E) (a : Ω) :=
  ∃ i, i ∉ retired a ((u e).time a) ∧ i ∈ retired a ((v e).time a)

theorem contractions (hv : InformationCost.Intervals N u v)
    (retired : Ω → ℕ → Finset (Fin n)) (a : Ω) (hr : Monotone (retired a)) :
    events (Contraction u v retired) a ≤ (n:ℝ) := by
  refine (table_entries hv _ _ (univ : Finset (Fin n))
    (fun i t => i ∈ retired a t) (fun _ _ _ h hi => hr h hi) ?_).trans_eq ?_
  · intro e he
    obtain ⟨i,hi⟩ := he
    exact ⟨i,mem_univ _,hi⟩
  · rw [card_univ,Fintype.card_fin]

variable [Fintype L] [Fintype J] (A : Marks M loss J I Z)

/-- Every strictly later birth is preceded by at least one local exit
condition. Registration failures and budget stops can end the last
epoch without registering another birth. -/
def Exits (retired : Ω → ℕ → Finset (Fin n)) (a : Ω) :=
  ∀ e, start e a → (∃ f, start f a ∧ (u e).time a < (u f).time a) →
    Contraction u v retired e a ∨ InformationCost.Moved s X (u e) (v e) a ∨
    Levels.over M a ((u e).time a) ∨ s.p 2240000 < A.atBirth a ((u e).time a) ∨
    cap s v loss e a

omit [Fintype L] in
theorem start_path (hv : InformationCost.Intervals N u v) (hs : s.n = (n:ℝ))
    (retired : Ω → ℕ → Finset (Fin n)) (a : Ω)
    (h₁ : Distinct u start a) (h₂ : Monotone (retired a)) (h₃ : A.Exits u v start retired a) :
    events start a ≤ 1 + s.n + events (fun e => InformationCost.Moved s X (u e) (v e)) a +
        Levels.expirations M a + A.expirations a + events (cap s v loss) a := by
  let rel := fun e => InformationCost.Moved s X (u e) (v e)
  let over := fun e x => start e x ∧ Levels.over M x ((u e).time x)
  let many := fun e x => start e x ∧ s.p 2240000 < A.atBirth x ((u e).time x)
  let flag₁ := fun e x => many e x ∨ cap s v loss e x
  let flag₂ := fun e x => over e x ∨ flag₁ e x
  let flag₃ := fun e x => rel e x ∨ flag₂ e x
  let flag₄ := fun e x => Contraction u v retired e x ∨ flag₃ e x
  have hh : ∀ e, start e a → Last u start e a ∨ flag₄ e a := by
    intro e he
    by_cases hn : ∀ f, start f a → (u f).time a ≤ (u e).time a
    · exact Or.inl ⟨he,hn⟩
    push Not at hn
    right
    rcases h₃ e he hn with h|h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨he,h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨he,h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  rw [hs]
  simp only [add_assoc]
  refine (events_cover start _ _ a hh).trans (add_le_add (final_one u start a h₁) ?_)
  refine (events_cover flag₄ _ flag₃ a fun _ h => h).trans
    (add_le_add (contractions u v hv retired a h₂) ?_)
  refine (events_cover flag₃ rel flag₂ a fun _ h => h).trans (add_le_add le_rfl ?_)
  refine (events_cover flag₂ over flag₁ a fun _ h => h).trans
    (add_le_add (charge_birth u v start hv a h₁ (Levels.over M)) ?_)
  exact (events_cover flag₁ many (cap s v loss) a fun _ h => h).trans
    (add_le_add (charge_birth u v start hv a h₁ (fun x t => s.p 2240000 < A.atBirth x t)) le_rfl)

theorem actual_starts (hs : Sizes s n L R) (hJ : (Fintype.card J : ℝ) ≤ s.p 1000)
    (hc : A.Covered) (F : InformationCost.Bounds s L n C (InformationCost.horizon L N))
    (hv : InformationCost.Intervals N u v) (retired : Ω → ℕ → Finset (Fin n))
    (hr : ∀ a, 0 < H.μ.p a → Distinct u start a ∧ Monotone (retired a) ∧
      A.Exits u v start retired a) :
    (∑ e, prob H.μ.p (start e)) ≤
      s.p 1 * (s.p 32000024 + s.p 31360000 * removed H.μ loss) := by
  apply A.starts hs hJ hc F u v hv (fun e => InformationCost.Moved s X (u e) (v e))
    (cap s v loss) start (fun _ _ _ h => h) (cap_bound v)
  intro a ha
  obtain ⟨h₁,h₂,h₃⟩ := hr a ha
  exact A.start_path u v start hv hs.actual retired a h₁ h₂ h₃

end Marks
end
end SFM.EpochCounts
