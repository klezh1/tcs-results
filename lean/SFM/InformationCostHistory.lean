module

public import SFM.InformationCostJournal

/-!
# Paying for tests and ordinary expirations on the original history

These bounds do not require any input graphs or journal certificates.
The new records at a launch are fixed by that history. No future
observation enters the decision of whether to round up a distance.
The test itself can have a different length on different launch fibers.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Budget Resample Movement Ticks Information
open scoped Classical
noncomputable section

variable {L Ω T ι ε : Type*} [Fintype L] [Fintype Ω]
    {H : History Ω T} {s : Scale} {n C R : ℕ}

/-- The required numerical inequalities hold eventually, for any
history of the stated polynomial duration and n+2 labels. -/
theorem padded_bounds (hn : s.n = n) (hn' : 2 ≤ n) (hL : Fintype.card L ≤ 2*n)
    (ht : R ≤ n^C)
    (large : 14 * (logs n (C+8))^3 ≤ (n : ℝ)^((1 : ℝ) / 32000000)) :
    Bounds s L n (C+8) (horizon L R) :=
  ⟨hn, hn', hL, horizon_le L hn' hL ht, by simpa [Scale.p, hn] using large⟩

theorem lift_start (L : Type*) [Fintype L] (u : Stop H) {a : Ω} (ha : 0 < H.μ.p a) :
    startLaw (lift L u) ha = startLaw u ha := by
  unfold startLaw
  congr 1
  exact lift_row L u a

variable (X : L → Ω → Bool) (s : Scale) (n R : ℕ) (erase : ε → Ω → Option ℕ)

def records (u : Stop H) :=
  Journal.startRecords unit (books H X s n R erase) unit_pos (lift L u)

theorem records_at (u : Stop H) (l : Levels n) (x : Ω) :
    (records X s n R erase u).record l x =
      (books H X s n R erase l).logbook (stamp L (u.time x)) x := rfl

variable [Fintype ι] [Fintype ε]

/-- Cost from profitable experiments on an arbitrary finite public history.
Only positive allowances need an experiment. -/
theorem tests_from_history (F : Bounds s L n C (horizon L R))
    (u v : ι → Stop H) (hv : Intervals R u v) {b : ℝ} (hb : 0 < b) (Q : ι → Ω → ℝ)
    (profit : ∀ i a, ∀ ha : 0 < H.μ.p a, 0 < Q i a →
      ∃ (Y : Type*) (trial : Ω → Y), SameAt (u i) (v i) a trial ∧
        (s.p 64 / s.n) * Q i a ≤
          energy X (records X s n R erase (u i)) b s.n (startLaw (u i) ha).p -
          avg (startLaw (u i) ha) (fun x =>
            energy X (records X s n R erase (u i)) b s.n (kernel (startLaw (u i) ha) trial x))) :
    avg H.μ (fun a => ∑ i, Q i a) ≤
      s.p 1 * s.p 31999936 * (s.p 32000000 + s.p 31360000 * Journal.erasureMass H erase) := by
  rw [← lift_mass L H erase]
  refine tests_le (books H X s n R erase) (liftErase L erase) F (registered _ _ _ _ _ _)
    _ _ (lift_intervals L u v hv) hb Q ?_
  intro i a ha hq
  obtain ⟨Y, trial, he, hg⟩ := profit i a ha hq
  refine ⟨Y, trial, lift_trial L _ _ _ _ he, ?_⟩
  rw [lift_start L (u i) ha]
  exact hg

/-- The ordinary expirations on any history cost no erasure term. -/
theorem expirations_from_history (F : Bounds s L n C (horizon L R))
    (u v : ι → Stop H) (hv : Intervals R u v) (E : ι → Ω → Prop)
    (change : ∀ i a, 0 < H.μ.p a → E i a → Moved s X (u i) (v i) a) :
    (∑ i, prob H.μ.p (E i)) ≤ s.p 32000016 := by
  let empty := fun (_ : Unit) (_ : Ω) => (none : Option ℕ)
  refine expirations_le (books H X s n R empty) F (registered _ _ _ _ _ _).graph
    _ _ (lift_intervals L u v hv) E (fun i a _ _ => decoder _ _ _ _ _ _ _ a) ?_
  intro i a ha he
  simp only [Moved, lift_row]
  exact change i a ha he

theorem expected_erasures :
    Journal.erasureMass H erase =
      avg H.μ (fun a => ∑ e, flag (fun x => erase e x ≠ none) a) := by
  unfold Journal.erasureMass
  rw [avg_sum]
  rfl

/-- A length chosen from the public information at time i specifies the
entire batch even if the implementation might truncate it. Length zero
marks a slot without a launch. -/
structure Batches (H : History Ω T) (R : ℕ) where
  len : Fin R → Ω → ℕ
  publicLength : ∀ i a b, H.info i.val a = H.info i.val b → len i a = len i b
  enough : ∀ i a, i.val + len i a ≤ R
  wait : ∀ i j, i < j → ∀ a, 0 < len j a → i.val + len i a ≤ j.val

namespace Batches
variable {R} (B : Batches H R)

def finish (i : Fin R) : Stop H where
  time a := i.val + B.len i a
  known := by
    intro t a b he hl
    exact congrArg (i.val + ·) (B.publicLength i _ _
      (H.earlier ((Nat.le_add_right _ _).trans hl) he))

theorem intervals : Intervals R (launch H) B.finish := by
  refine ⟨fun _ _ => Nat.le_add_right _ _, B.enough, separate_launch B.finish ?_⟩
  intro i j hij a h
  change j.val < j.val + B.len j a at h
  exact B.wait i j hij a (by omega)

theorem finish_at (i : Fin R) (a x : Ω)
    (hx : (launch H i).view x = (launch H i).view a) :
    (B.finish i).time x = (launch H i).time a + B.len i a :=
  congrArg (i.val + ·) (B.publicLength i _ _ ((launch H i).view_sound hx))

end Batches
end
end SFM.InformationCost
