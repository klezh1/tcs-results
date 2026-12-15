module

public import SFM.FilterCleanup

/-!
# Realizing the epoch graph traces on a refining public timeline

A slot can be an internal sweep that makes no observation. Such slots
repeat the ordinary posterior. Inactive slots keep the old store, so
the horizon may include the public times before and after the epoch.
All decisions at a slot are functions of that slot's information.
-/

@[expose] public section
namespace SFM.FilterSweep
open Finset Movement Resample Information Ticks Budget InformationCost FilterEpoch
open scoped Classical
noncomputable section

variable {L Ω T : Type*} [Fintype L] [Fintype Ω] {n N : ℕ} {H : History Ω T}

/-- A null public fiber can use any fixed law. -/
def current (H : History Ω T) (t : ℕ) (a : Ω) : Law Ω :=
  if ht : ∑ x, kernel H.μ (H.info t) a x = 1 then
    ⟨_, kernel_nonneg H.μ (H.info t) a, ht⟩ else H.μ

theorem current_p (t : ℕ) {a : Ω} (ha : 0 < H.μ.p a) :
    (current H t a).p = kernel H.μ (H.info t) a := by
  rw [current, dite_eq_left (kernel_total _ _ ha)]

theorem current_eq {t : ℕ} {a b : Ω} (he : H.info t a = H.info t b) :
    current H t a = current H t b := by
  have h := fiber_eq H.μ (H.info t) he
  unfold current
  split <;> split
  · congr 1
  · exfalso
    rename_i h₁ h₂
    exact h₂ (by rwa [← h])
  · exfalso
    rename_i h₁ h₂
    exact h₁ (by rwa [h])
  · rfl

structure Timeline (H : History Ω T) (X : L → Ω → Bool) (n : ℕ) where
  awake : ℕ → Ω → Prop
  known : ∀ t a b, H.info t a = H.info t b → (awake t a ↔ awake t b)
  keep : ℕ → Ω → Prop

namespace Timeline
variable {X : L → Ω → Bool} (D : Timeline H X n)

def frame : ℕ → Ω → Store L n
  | 0, _ => start L n
  | t+1, a => if D.awake t a
    then (sweep X (current H t a) (D.keep t) H.μ (frame t a)).next
    else frame t a

def action (t : ℕ) (a : Ω) := sweep X (current H t a) (D.keep t) H.μ (D.frame t a)

def fresh (t : ℕ) (a : Ω) :=
  if D.awake t a then (D.action t a).exceptions.pairs else []

def inside (l : Levels n) (t : ℕ) (a : Ω) :=
  if D.awake t a then ((D.action t a).update l).inner else []

def outside (l : Levels n) (t : ℕ) (a : Ω) :=
  if D.awake t a then ((D.action t a).update l).outer else []

def weight (t : ℕ) (a : Ω) := g X (current H t a) (D.keep t)

def retire (l : Levels n) (i j : L) (t : ℕ) (a : Ω) :=
  D.awake t a ∧ (j ∈ (D.frame (t+1) a).cover ∨ 4 * unit l < D.weight t a i j)

theorem frame_next (t : ℕ) (a : Ω) :
    D.frame (t+1) a = if D.awake t a then (D.action t a).next else D.frame t a := by
  rw [frame]
  rfl

theorem frame_eq {t : ℕ} {a b : Ω} (he : H.info t a = H.info t b) :
    D.frame t a = D.frame t b := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hf := H.refines t _ _ he
    rw [frame, frame, D.known t a b hf, current_eq hf, ih hf]

theorem frame_next_eq {t : ℕ} {a b : Ω} (he : H.info t a = H.info t b) :
    D.frame (t+1) a = D.frame (t+1) b := by
  rw [frame, frame, D.known t a b he, current_eq he, D.frame_eq he]

theorem fresh_eq {t : ℕ} {a b : Ω} (he : H.info t a = H.info t b) :
    D.fresh t a = D.fresh t b := by
  rw [fresh, fresh, D.known t a b he]
  unfold action
  rw [current_eq he, D.frame_eq he]

theorem inside_eq (l : Levels n) {t : ℕ} {a b : Ω} (he : H.info t a = H.info t b) :
    D.inside l t a = D.inside l t b := by
  rw [inside, inside, D.known t a b he]
  unfold action
  rw [current_eq he, D.frame_eq he]

theorem outside_eq (l : Levels n) {t : ℕ} {a b : Ω} (he : H.info t a = H.info t b) :
    D.outside l t a = D.outside l t b := by
  rw [outside, outside, D.known t a b he]
  unfold action
  rw [current_eq he, D.frame_eq he]

theorem retire_eq (l : Levels n) (i j : L) {t : ℕ} {a b : Ω} (he : H.info t a = H.info t b) :
    D.retire l i j t a ↔ D.retire l i j t b := by
  rw [retire, retire, D.known t a b he, D.frame_next_eq he, weight, weight, current_eq he]

theorem cover_next (t : ℕ) (a : Ω) :
    (D.frame (t+1) a).cover = (D.frame t a).cover ∪ touched (D.fresh t a) := by
  rw [frame_next, fresh]
  split
  · rfl
  · simp [touched]

theorem inside_next (l : Levels n) (t : ℕ) (a : Ω) :
    ((D.frame (t+1) a).data l).inside =
      D.inside l t a ++ ((D.frame t a).data l).inside := by
  by_cases h : D.awake t a
  · rw [frame_next, inside, ite_eq_left h, ite_eq_left h]
    rfl
  · rw [frame_next, inside, ite_eq_right h, ite_eq_right h]
    rfl

theorem receipts_next (l : Levels n) (t : ℕ) (a : Ω) :
    (D.frame (t+1) a).receipts l =
      D.outside l t a ++ (D.frame t a).receipts l := by
  rw [frame_next, outside]
  split <;> rfl

def kept (l : Levels n) (t : ℕ) (a : Ω) :=
  if D.awake t a then
    held ((D.frame t a).data l) (D.frame (t+1) a).cover (D.weight t a) (unit l)
  else ((D.frame t a).data l).outer

theorem outside_next (l : Levels n) (t : ℕ) (a : Ω) :
    ((D.frame (t+1) a).data l).outer = D.outside l t a ++ D.kept l t a := by
  by_cases h : D.awake t a
  · rw [frame_next, ite_eq_left h, outside, ite_eq_left h, kept, ite_eq_left h,
      frame_next, ite_eq_left h]
    rfl
  · rw [frame_next, ite_eq_right h, outside, ite_eq_right h, kept, ite_eq_right h]
    rfl

theorem kept_iff (l : Levels n) (t : ℕ) (a : Ω) (i j : L) :
    (i,j) ∈ D.kept l t a ↔ (i,j) ∈ ((D.frame t a).data l).outer ∧ ¬D.retire l i j t a := by
  by_cases h : D.awake t a
  · simp [kept, retire, h, held_iff]
  · simp [kept, retire, h]

theorem growing (a : Ω) {t j : ℕ} (ht : t ≤ j) :
    (D.frame t a).cover ⊆ (D.frame j a).cover := by
  induction ht with
  | refl => exact Subset.refl _
  | step _ ih =>
    rw [D.cover_next]
    exact ih.trans subset_union_left

theorem outside_regular (t : ℕ) (a : Ω) (ht : D.awake t a) :
    ∀ i ∈ univ \ (D.frame (t+1) a).cover, ∀ j ∈ univ \ (D.frame (t+1) a).cover,
      born H.μ X (i,j) ≤ 2 * D.weight t a i j := by
  rw [D.frame_next, ite_eq_left ht]
  exact (D.action t a).regular

theorem inside_short (l : Levels n) (t : ℕ) (a : Ω) (i j : L)
    (h : (i,j) ∈ D.inside l t a) : D.awake t a ∧ D.weight t a i j ≤ 5 * unit l := by
  rw [inside] at h
  split at h
  · exact ⟨by assumption, ((D.action t a).update l).short i j h⟩
  · contradiction

theorem outside_short (l : Levels n) (t : ℕ) (a : Ω) (i j : L)
    (h : (i,j) ∈ D.outside l t a) : D.awake t a ∧ i ∈ (D.frame (t+1) a).cover ∧
      j ∉ (D.frame (t+1) a).cover ∧ D.weight t a i j ≤ unit l := by
  rw [outside] at h
  rw [D.frame_next]
  split at h
  · next hh =>
    rw [ite_eq_left hh]
    exact ⟨hh, ((D.action t a).update l).cheap i j h⟩
  · contradiction

end Timeline

end
end SFM.FilterSweep
