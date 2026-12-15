module

public import SFM.FilterSlotCover

/-!
# Charging a crossing insertion at its own retirement time

Each proposed pair has at most one activation per sweep. Endpoints that
enter the cover pay by the injection argument. Only a retirement before
such entry is charged against the posterior at the stopping time.
-/

@[expose] public section
namespace SFM.FilterSweep.Timeline
open Finset Movement Resample Information Ticks Budget InformationCost FilterEpoch
open scoped Classical
noncomputable section

variable {L Ω T : Type*} [Fintype L] [Fintype Ω] {n N : ℕ} {H : History Ω T}
  {X : L → Ω → Bool} {lost : Ω → Prop}
  (D : Timeline H X n) (l : Levels n)

abbrev CrossKey (L : Type*) (N : ℕ) := Fin N × (L × L)
abbrev CrossId (L : Type*) [Fintype L] (N : ℕ) := Fin (Fintype.card (CrossKey L N))
def key (i : CrossId L N) : CrossKey L N := (Fintype.equivFin _).symm i

def additions (N : ℕ) : Epoch.Selections Ω (CrossId L N) (ℕ × T) where
  view i := (launch H (key i).1).view
  active i a := (key i).2 ∈ D.outside l (key i).1.val a
  publicChoice i a b he := by rw [D.outside_eq l (show H.info (key i).1.val a =
    H.info (key i).1.val b from (Prod.mk.inj he).2)]

variable (i : CrossId L N)

def retiredAt (x : Ω) (t : ℕ) :=
  t = N ∨ (key i).1.val < t ∧ D.retire l (key i).2.1 (key i).2.2 t x

theorem end_exists (x : Ω) : ∃ t, D.retiredAt l i x t := ⟨N, .inl rfl⟩

def endTime (x : Ω) := Nat.find (D.end_exists l i x)

theorem end_spec (x : Ω) : D.retiredAt l i x (D.endTime l i x) :=
  Nat.find_spec (D.end_exists l i x)

theorem end_le_iff (x : Ω) (j : ℕ) :
    D.endTime l i x ≤ j ↔ ∃ t, t ≤ j ∧ D.retiredAt l i x t := by
  constructor
  · intro h
    exact ⟨_, h, D.end_spec l i x⟩
  · rintro ⟨t, ht, h⟩
    exact (Nat.find_min' _ h).trans ht

theorem end_known {t : ℕ} {a b : Ω} (he : H.info t a = H.info t b) :
    D.endTime l i a ≤ t ↔ D.endTime l i b ≤ t := by
  rw [end_le_iff, end_le_iff]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [retiredAt, retiredAt, D.retire_eq _ _ _ (H.earlier hj he)]

def ending : Stop H where
  time := D.endTime l i
  known := by
    intro t a b he ht
    have hb := (D.end_known l i he).mp ht
    exact le_antisymm ((D.end_known l i (H.earlier hb he)).mpr le_rfl)
      ((D.end_known l i (H.earlier ht he)).mp le_rfl)

theorem end_after (a : Ω) : (key i).1.val < D.endTime l i a := by
  rcases D.end_spec l i a with h | h
  · exact (key i).1.isLt.trans_eq h.symm
  · exact h.1

theorem end_before (a : Ω) : D.endTime l i a ≤ N :=
  (D.end_le_iff l i a N).mpr ⟨_, le_rfl, .inl rfl⟩

/-- The second check distinguishes retirement by a large posterior
from a vertex that just joined the exception set. -/
def expensive (N : ℕ) : Epoch.Selections Ω (CrossId L N) (ℕ × T) where
  view i := (D.ending l i).view
  active i a := (D.additions l N).active i a ∧ D.endTime l i a < N ∧
    (key i).2.2 ∉ (D.frame (D.endTime l i a+1) a).cover
  publicChoice i a b he := by
    have ht : D.endTime l i a = D.endTime l i b := (Prod.mk.inj he).1
    have he' : H.info (D.endTime l i b) a = H.info (D.endTime l i b) b :=
      (D.ending l i).view_sound he
    have h₀ := H.earlier (D.end_after l i b).le he'
    change (_ ∈ _ ∧ _) ↔ (_ ∈ _ ∧ _)
    rw [ht, D.frame_next_eq he']
    exact and_congr (by rw [D.outside_eq l h₀]) Iff.rfl

def entry (a : Ω) := D.keep (key i).1.val a
def exit (a : Ω) := D.keep (D.endTime l i a) a

theorem high {a : Ω} (h : (D.expensive l N).active i a) :
    D.awake (D.endTime l i a) a ∧
      4 * unit l ≤ D.weight (D.endTime l i a) a (key i).2.1 (key i).2.2 := by
  have hh := ((D.end_spec l i a).resolve_left (ne_of_lt h.2.1)).2
  exact ⟨hh.1, (hh.2.resolve_left h.2.2).le⟩

theorem entry_cheap (a : Ω) (ha : 0 < H.μ.p a) (hi : (D.additions l N).active i a) :
    gap (D.entry i) (X (key i).2.1) (X (key i).2.2)
      (kernel H.μ ((D.additions l N).view i) a) ≤ unit l := by
  have hh := (D.outside_short l (key i).1.val a _ _ hi).2.2.2
  rw [weight, g, current_p _ ha] at hh
  change gap _ _ _ (kernel H.μ (launch H (key i).1).view a) ≤ _
  rw [Stop.row]
  exact hh

theorem exit_costly (a : Ω) (ha : 0 < H.μ.p a) (hi : (D.expensive l N).active i a) :
    4 * unit l ≤ gap (D.exit l i) (X (key i).2.1) (X (key i).2.2)
      (kernel H.μ ((D.expensive l N).view i) a) := by
  have hh := (D.high l i hi).2
  rw [weight, g, current_p _ ha, gap_eq] at hh
  rw [gap_eq]
  refine hh.trans_eq ?_
  change prob (kernel H.μ (H.info ((D.ending l i).time a)) a) _ =
    prob (kernel H.μ (D.ending l i).view a) _
  rw [← Stop.row]
  apply sum_congr rfl
  intro x _
  by_cases he : (D.ending l i).view x = (D.ending l i).view a
  · have ht : D.endTime l i x = D.endTime l i a := (Prod.mk.inj he).1
    simp only [flag, exit, ht]
    split_ifs <;> rfl
  · simp [kernel, he]

theorem nested (V : Legal D N lost) (a : Ω) (h : (D.expensive l N).active i a) :
    (D.additions l N).active i a ∧ (D.exit l i a → D.entry i a) :=
  ⟨h.1, V.nested a _ _ (D.end_after l i a) h.2.1
    (D.outside_short l _ _ _ _ h.1).1 (D.high l i h).1⟩

end
end SFM.FilterSweep.Timeline
