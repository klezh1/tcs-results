module

public import SFM.InformationCostReplay

/-!
# Posterior graphs and experiments for a finite-prior rule

The current list of observed letters and the prior suffice to evaluate
every graph predicate. An exclusion predicate specifies, for each row,
whether that row is removed at this prefix. This does not reveal the
chosen row. The local experiment starts with the actual paid addresses.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Budget Resample Movement Information RelativeGain Prior
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ L ε : Type} {S : List Q → Type}
    [Fintype ι] [Fintype B] [Fintype R] [Fintype L]
    (P : Kernels.Problem Ω Code Q A R Y S) (F : Rule ι Q R Y B σ S)
    (π : Kernels.Law Ω ι) (z : σ)

abbrev ruleHistory (T : ℕ) :=
  (F.machine P π.sample).history P π (State.initial π z) T

def prefixWeights (l : List (Letter R B)) (t : ℕ) :=
  (F.read P π z (l.take t)).weight

variable (X : L → ι → Bool) (E : ℕ → List (Letter R B) → ι → Prop)
    (s : Scale) (n T : ℕ)

def prefixRecords (l : List (Letter R B)) :=
  rowRecords X (prefixWeights P F π z l) (fun t => E t (l.take t)) s n T l.length

/-- Each charged removal must correspond exactly to the row predicate on
the prefix where it happens. No visibility of this event is required. -/
def rowRemoval (erase : ε → Point ι R B T → Option ℕ) : Prop :=
  ∀ a, 0 < (ruleHistory P F π z T).μ.p a → ∀ j, j ≤ T →
    ((∃ e, erase e a = some j) ↔ E j ((List.ofFn a.2).take j) a.1)

omit [Fintype L] in
theorem eligible_by_rows (a : Point ι R B T) {t : ℕ} (ht : t ≤ T) (d : ℝ) :
    eligible (ruleHistory P F π z T) (bits Prod.fst X) d t a =
      rowEligible X (F.read P π z ((List.ofFn a.2).take t)).weight d := by
  funext i j
  have h := (F.machine P π.sample).posterior P π (State.initial π z) a ht
    (flag (fun x => X i x ≠ X j x))
  simp only [eligible, rowEligible, prob, Rule.read_weight]
  exact congrArg (· ≤ d) h

variable (erase : ε → Point ι R B T → Option ℕ)

/-- Agreement with the global frozen word at every supported row of the
launch fiber. Prefix decisions never need an unread letter. -/
theorem frozen_rule (hr : rowRemoval P F π z E T erase)
    (u : Stop (ruleHistory P F π z T)) (a : Point ι R B T) (ht : u.time a ≤ T)
    (l : Levels n) (x : Point ι R B T)
    (hx : 0 < kernel (ruleHistory P F π z T).μ u.view a x) :
    (records (bits Prod.fst X) s n T erase u).record l x =
      (prefixRecords P F π z X E s n T ((List.ofFn a.2).take (u.time a))).record l x.1 := by
  let H := ruleHistory P F π z T
  let obs := (List.ofFn a.2).take (u.time a)
  have hv : u.view x = u.view a := by
    by_contra h
    simp [kernel, h] at hx
  have hp : 0 < H.μ.p x := lt_of_le_of_ne (H.μ.nonneg _) fun e => hx.ne' (by
    change kernel H.μ u.view a x = 0
    simp [kernel, ← e])
  have htime : u.time x = u.time a := (Prod.mk.inj hv).1
  have hl : obs.length = u.time x := by
    rw [htime]
    simp [obs, ht]
  have htake (j : ℕ) (hj : j ≤ u.time x) : obs.take j = (List.ofFn x.2).take j := by
    have he : obs = (List.ofFn x.2).take (u.time a) := (u.view_sound hv).symm
    rw [he, List.take_take, min_eq_left (hj.trans htime.le)]
  change _ = (prefixRecords P F π z X E s n T obs).record _ _
  rw [prefixRecords, hl]
  apply replay_word
  · intro j hj
    rw [prefixWeights, htake j hj]
    exact eligible_by_rows P F π z X T x ((hj.trans htime.le).trans ht) (unit l)
  · intro j hj
    rw [htake j hj]
    exact hr x hp j ((hj.trans htime.le).trans ht)

/-- The candidate computation uses only the state reached by its prefix.
The proposed observation horizon k is fixed at launch. -/
def nextLaw (l : List (Letter R B)) (h : (F.read P π z l).positive) (k : ℕ) :=
  let a := F.read P π z l
  trialLaw P π.sample (F.machine P π.sample) a a.paid (a.rows h) k

theorem nextLaw_eq (a : Point ι R B T) {t : ℕ} (ht : t ≤ T)
    (ha : 0 < (ruleHistory P F π z T).μ.p a) (k : ℕ) :
    nextLaw P F π z ((List.ofFn a.2).take t) (F.read_positive P π z a ht ha) k =
      localTrial P (F.machine P π.sample) π (State.initial π z) a ht ha k := by
  let l := (List.ofFn a.2).take t
  have hpaid : (F.read P π z l).paid =
      ((F.machine P π.sample).finish (State.initial π z) [] l).2 :=
    (F.finish_state P π.sample (State.initial π z) l).1
  have hrows : (F.read P π z l).rows (F.read_positive P π z a ht ha) =
      (F.machine P π.sample).atNode P π (State.initial π z) a ht ha := by
    unfold State.rows Machine.atNode
    congr 1
    funext i
    simp only [State.mass, Rule.read_weight, l]
  change trialLaw P π.sample _ _ (F.read P π z l).paid
    ((F.read P π z l).rows (F.read_positive P π z a ht ha)) k = _
  rw [hpaid, hrows]
  rfl

end
end SFM.InformationCost
