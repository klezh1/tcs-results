module

public import SFM.FilterWatches
public import SFM.InformationCostHistory

/-!
# Counting refresh triggers directly on a public history

Each watch refers to the last epoch birth at its launch. Even at its
terminal observation we use the same birth, so a refresh crossing an
expiration never consults the next epoch's reset flag.
-/

@[expose] public section
namespace SFM.FilterTrigger
open Finset Movement Resample Information Ticks Budget InformationCost
open scoped Classical
noncomputable section

variable {Ω T ι ε L : Type*} [Fintype Ω] {H : History Ω T}
  (erase : ε → Ω → Option ℕ)

/-- The sole hidden record required is the first deletion time per epoch. -/
def alive (birth : Ω → ℕ) (u : Stop H) (x : Ω) :=
  ∀ t, birth x ≤ t → t ≤ u.time x → ¬ ∃ e, erase e x = some t

theorem still_alive (birth : Ω → ℕ) (u v : Stop H) (hu : ∀ x, u.time x ≤ v.time x)
    (x : Ω) (hx : alive erase birth v x) : alive erase birth u x :=
  fun t h h' => hx t h (h'.trans (hu x))

variable (L) [Fintype L] (u v : ι → Stop H) (birth : ι → Ω → ℕ)

theorem lost_between (i : ι) (a : Ω)
    (h : alive erase (birth i) (u i) a ∧ ¬ alive erase (birth i) (v i) a) :
    ∃ e, during (fun j => lift L (u j)) (fun j => lift L (v j)) (liftErase L erase) i e a := by
  obtain ⟨h₁, h₂⟩ := h
  unfold alive at h₂
  push Not at h₂
  obtain ⟨t, ht, hv, e, he⟩ := h₂
  have hu : (u i).time a < t :=
    lt_of_not_ge fun hh => h₁ t ht hh ⟨e, he⟩
  have h₃ := stamp_strict L hu
  have h₄ := (stamp_strict L).monotone hv
  rw [← flag_slot] at h₃ h₄
  exact ⟨e, flagSlot L t, by simp [liftErase, he],
    show stamp L ((u i).time a) ≤ flagSlot L t by
      have h₅ := flag_slot L t
      have h₆ := flag_slot L ((u i).time a)
      omega,
    show flagSlot L t < stamp L ((v i).time a) by
      have h₅ := flag_slot L t
      have h₆ := flag_slot L ((v i).time a)
      omega⟩

variable {L} (X : L → Ω → Bool) {s : Scale} {n C N : ℕ}

/-- Test conditions at the watch launch only. -/
structure Ready (s : Scale) (i : ι) (a : Ω) : Prop where
  known : ∀ x, (u i).view x = (u i).view a → birth i x = birth i a
  kept : 1 - prob (kernel H.μ (u i).view a) (alive erase (birth i) (u i)) ≤ s.p (-31360000)
  floor : ∀ l r,
    let p := kernel H.μ (u i).view a
    let G := alive erase (birth i) (u i)
    0 < gap G (X l) (X r) p → s.p (-32000064) ≤ gap G (X l) (X r) p / prob p G

theorem live_of_ready {i : ι} {a : Ω} (h : Ready erase u birth X s i a) :
    Live (books H X s n N erase) s (lift L (u i)) a (alive erase (birth i) (u i)) := by
  refine ⟨decoder _ _ _ _ _ _ _ _, ?_, ?_, ?_⟩
  · apply decoder_flag _ _ _ _ _ _ _ _ _ (birth i a)
    intro x hx
    have he := RelativeGain.positive_view (u i) hx
    have ht : (u i).time x = (u i).time a := congrArg Prod.fst he
    rw [alive, h.known x he, ht]
  · rw [lift_row]
    exact h.kept
  · rw [lift_row]
    exact h.floor

def Changed (s : Scale) (i : ι) (a : Ω) :=
  ∃ l r o, s.p (-960000) *
      gap (alive erase (birth i) (u i)) (X l) (X r) (kernel H.μ (u i).view a) <
    |prob (kernel H.μ (v i).view a) (event (alive erase (birth i) (v i)) (X l) (X r) o) -
     prob (kernel H.μ (u i).view a) (event (alive erase (birth i) (u i)) (X l) (X r) o)|

variable [Fintype ι] [Fintype ε]

/-- No input graph or erasure decoder is needed for this form of the bound. -/
theorem from_history (F : Bounds s L n C (horizon L N)) (hv : Intervals N u v)
    (Tg : ι → Ω → Prop)
    (ht : ∀ i a, 0 < H.μ.p a → Tg i a →
      Ready erase u birth X s i a ∧ Changed erase u v birth X s i a)
    (hB : Journal.erasureMass H erase ≤ s.p 544000) :
    ∑ i, prob H.μ.p (Tg i) ≤ s.p 34592005 := by
  refine stored_refresh (books H X s n N erase) (liftErase L erase) F (registered _ _ _ _ _ _)
    _ _ (lift_intervals L u v hv) (fun i => alive erase (birth i) (u i))
    (fun i => alive erase (birth i) (v i)) Tg
    (fun i => still_alive erase _ _ _ (hv.order i))
    (fun i a _ => lost_between L erase u v birth i a) ?_ ?_
  · intro i a ha hT
    obtain ⟨hr, hc⟩ := ht i a ha hT
    refine ⟨live_of_ready _ _ _ _ hr, ?_⟩
    simpa only [Changed, lift_row] using hc
  · rwa [lift_mass]

end
end SFM.FilterTrigger
