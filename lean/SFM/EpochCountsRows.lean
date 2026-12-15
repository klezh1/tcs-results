module
public import SFM.EpochCountsLaunch
public import SFM.InformationCostRule

/-!
# Recovering every support from the row likelihoods alone

A boundary record marks a check with the epoch's creation time and
the unfixed roster. Together with the stored unnormalized likelihoods
this is enough to replay all endpoint selections through the present
visit. No path information from later than this visit is consulted.
-/

@[expose] public section
namespace SFM.EpochCounts
open Finset Movement Resample Information Ticks Ticks.History Budget Prior RelativeGain
open InformationCost
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ L E K : Type} {S : List Q → Type}
    [Fintype ι] [Fintype B] [Fintype R] {T : ℕ}

abbrev Check (L : Type) := Option (ℕ × Finset L)

namespace Ledger

variable (X : L → ι → Bool) (s : Scale) (r : K → ℝ)
    (w : ℕ → ι → ℝ) (c : ℕ → Check L)

def read (t : ℕ) := (c t).map fun b =>
  (⟨b.1,b.2,Readout.weights X (w b.1)⟩ : Launch L)

/-- Before t, only past records with stamps strictly below t are read. -/
def replay : ℕ → Ledger L K
  | 0 => empty
  | t+1 => (replay t).after s r t (read X w c t) (Readout.weights X (w t))

theorem causal {w' : ℕ → ι → ℝ} {c' : ℕ → Check L} {t : ℕ}
    (hw : ∀ j < t, w j = w' j) (hc : ∀ j < t, c j = c' j)
    (hb : ∀ j < t, ∀ b, c j = some b → b.1 ≤ j) :
    replay X s r w c t = replay X s r w' c' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : read X w c t = read X w' c' t := by
      rw [read,read,← hc _ (Nat.lt_succ_self t)]
      cases he : c t with
      | none => rfl
      | some b =>
        simp only [Option.map, hw b.1 (Nat.lt_succ_of_le (hb _ (Nat.lt_succ_self _) b he))]
    rw [replay,replay,ih (fun j hj => hw j (Nat.lt_succ_of_lt hj))
      (fun j hj => hc j (Nat.lt_succ_of_lt hj))
      (fun j hj => hb j (Nat.lt_succ_of_lt hj)), h, hw t (Nat.lt_succ_self _)]

end Ledger

namespace Schedule

variable (P : Kernels.Problem Ω Code Q A R Y S) (F : Rule ι Q R Y B σ S)
    (π : Kernels.Law Ω ι) (z : σ) (X : L → ι → Bool)

theorem row_eq (a : Point ι R B T) {t : ℕ} (ht : t ≤ T) :
    Readout.raw (bits Prod.fst X)
        (kernel (ruleHistory P F π z T).μ ((ruleHistory P F π z T).info t) a) =
    Readout.weights X (F.read P π z ((List.ofFn a.2).take t)).weight := by
  unfold Readout.weights Readout.raw
  congr 1
  · funext i
    have h := (F.machine P π.sample).posterior P π (State.initial π z) a ht
      (flag (fun x => X i x = true))
    simp only [means,bit,prob,Rule.read_weight,div_mul_eq_mul_div,← sum_div]
    exact h
  · funext i j
    have h := (F.machine P π.sample).posterior P π (State.initial π z) a ht
      (flag (fun x => X i x ≠ X j x))
    simp only [gap_eq,true_and,prob,Rule.read_weight,div_mul_eq_mul_div,← sum_div]
    exact h

variable (U : Schedule (ruleHistory P F π z T) L E T)

def checkAt (a : Point ι R B T) (t : ℕ) : Check L :=
  if h : ∃ e, U.available t a e then
    some ((U.born h.choose).time a,U.active h.choose a) else none

theorem stamp_le (a : Point ι R B T) (t : ℕ) (b : ℕ × Finset L)
    (h : U.checkAt P F π z a t = some b) : b.1 ≤ t := by
  unfold checkAt at h
  split at h
  · next he => rw [← Option.some.inj h]; exact he.choose_spec.1.le
  · contradiction

theorem check_eq (a : Point ι R B T) (t : ℕ) :
    Ledger.read X (prefixWeights P F π z (List.ofFn a.2)) (U.checkAt P F π z a) t =
      U.launch (bits Prod.fst X) t a := by
  unfold Ledger.read checkAt launch
  split
  · next h =>
    have hu := (U.intervals.order h.choose a).trans (U.intervals.last h.choose a)
    simp only [Option.map,notice,source,(U.born h.choose).row,row_eq P F π z X a hu,
      prefixWeights]
  · rfl

variable [Fintype E] (s : Scale) (r : K → ℝ)

theorem replay_eq (a : Point ι R B T) {t : ℕ} (ht : t ≤ T + 1) :
    Ledger.replay X s r (prefixWeights P F π z (List.ofFn a.2)) (U.checkAt P F π z a) t =
      U.archive (bits Prod.fst X) s r t a := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Ledger.replay,ih (Nat.le_of_succ_le ht),U.check_eq,← U.step]
    simp only [row_eq P F π z X a (Nat.le_of_succ_le_succ ht),prefixWeights]

theorem from_memory (a : Point ι R B T) {t : ℕ} (ht : t ≤ T)
    (w : ℕ → ι → ℝ) (c : ℕ → Check L)
    (hw : ∀ j ≤ t, w j = (F.read P π z ((List.ofFn a.2).take j)).weight)
    (hc : ∀ j ≤ t, c j = U.checkAt P F π z a j) :
    Ledger.replay X s r w c (t+1) = U.archive (bits Prod.fst X) s r (t+1) a := by
  rw [← U.replay_eq P F π z X s r a (Nat.succ_le_succ ht)]
  exact (Ledger.causal X s r _ _ (fun j hj => (hw j (Nat.le_of_lt_succ hj)).symm)
    (fun j hj => (hc j (Nat.le_of_lt_succ hj)).symm)
    (fun j _ => U.stamp_le P F π z a j)).symm

end Schedule
end
end SFM.EpochCounts
