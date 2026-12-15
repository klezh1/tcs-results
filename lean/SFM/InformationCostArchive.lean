module

public import SFM.InformationCostMemory
public import SFM.InformationCostMacroTests

/-!
# Identification of the stored launch record

Every intermediate observation contributes its own row likelihoods to
the comparison graphs. A new exclusion can occur at any public boundary.
Both the compressed word and the hidden removals used in the accounting
are therefore read back exactly from the host's public memory.
-/

@[expose] public section
namespace SFM.InformationCost.Source
open Finset Prior Budget
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ ε L : Type} {S : List Q → Type}
    [Fintype B] (D : Source ι Q σ ε)

def tag (u : State ι Q (Mode ι Q R Y B σ τ S)) : ε :=
  match u.data with
  | .ready d => D.owner (repack u d)
  | .busy _ => D.blank

def marked (u : State ι Q (Mode ι Q R Y B σ τ S)) : ι → Prop :=
  match u.data with
  | .ready d => D.reject (repack u d)
  | .busy _ => fun _ => False

variable [Fintype ι] (P : Kernels.Problem Ω Code Q A R Y S)
    (M : Macro ι Q R Y B σ τ S) (π : Kernels.Law Ω ι) (z : σ)

def log : EpochLog ι R B ε :=
  ⟨fun _ l => D.tag (M.here P π z l), fun _ l => D.marked (M.here P π z l)⟩

def consistent (l : List (Letter R B)) (r : State ι Q σ) : Prop :=
  (D.past r.data).time = l.length ∧ ∀ j < l.length,
    (D.past r.data).weight j = (M.here P π z (l.take j)).weight ∧
    (D.past r.data).owner j = D.tag (M.here P π z (l.take j)) ∧
    (D.past r.data).reject j = D.marked (M.here P π z (l.take j))

theorem replay (hs : D.stores P π.sample M z) (l : List (Letter R B))
    (r : State ι Q σ) (hl : M.here P π z l = Macro.start r) (hr : r.positive) :
    D.consistent P M π z l r := by
  refine M.boundaries P π z (D.consistent P M π z) ⟨hs.1, by simp⟩ ?_ l r hl hr
  intro u a hu ha hp w hw hv
  obtain ⟨ht,hj⟩ := ha
  rw [consistent, hs.2 _ hp w hw]
  simp only [Memory.extend, ht, List.length_append]
  refine ⟨trivial, fun j h => ?_⟩
  by_cases h₁ : j < u.length
  · rw [List.take_append_of_le_length h₁.le]
    simp only [ite_eq_left h₁]
    exact hj _ h₁
  rw [List.take_append, List.take_of_length_le (le_of_not_gt h₁)]
  have hv' := M.supported_take P π z u w hv (j - u.length)
  have hw' : (w.take (j - u.length)).length = j - u.length := by
    rw [List.length_take, min_eq_left (by omega)]
  have hh := M.inspect_ready P π z u a hu hp _ hv' (by omega)
  simp only [ite_eq_right h₁]
  refine ⟨hh.1.symm, ?_⟩
  by_cases h₂ : j = u.length
  · rw [ite_eq_left h₂, ite_eq_left h₂, h₂, Nat.sub_self, List.take_zero,
      List.append_nil, hu]
    exact ⟨rfl,rfl⟩
  · obtain ⟨q,hq⟩ := hh.2.1 (by omega) (by omega)
    rw [ite_eq_right h₂, ite_eq_right h₂, tag, marked, hq]
    exact ⟨rfl,rfl⟩

theorem inclusive (hs : D.stores P π.sample M z) (l : List (Letter R B))
    (r : State ι Q σ) (hl : M.here P π z l = Macro.start r) (hr : r.positive)
    (j : ℕ) (hj : j ≤ l.length) :
    (D.now r).weight j = (M.here P π z (l.take j)).weight ∧
    (D.now r).owner j = D.tag (M.here P π z (l.take j)) ∧
    (D.now r).reject j = D.marked (M.here P π z (l.take j)) := by
  have h := D.replay P M π z hs l r hl hr
  simp only [now, Memory.put, h.1]
  rcases hj.eq_or_lt with he | he
  · rw [he, List.take_length, hl]
    simp only [lt_self_iff_false, ite_false]
    exact ⟨rfl,rfl,rfl⟩
  · simp only [ite_eq_left he]
    exact h.2 j he

theorem agree_fresh (hs : D.stores P π.sample M z) (l : List (Letter R B))
    (r : State ι Q σ) (hl : M.here P π z l = Macro.start r) (hr : r.positive)
    (j : ℕ) (hj : j ≤ l.length) :
    (D.now r).fresh j = (D.log P M π z).fresh j (l.take j) := by
  have hh := D.inclusive P M π z hs l r hl hr
  funext i
  rw [Memory.fresh, EpochLog.fresh, (hh _ hj).2.2, (hh _ hj).2.1]
  apply propext
  refine and_congr Iff.rfl (forall_congr' fun k => forall_congr' fun hk => ?_)
  rw [List.take_take, min_eq_left hk.le, (hh k (hk.le.trans hj)).2.2, (hh k (hk.le.trans hj)).2.1]
  exact Iff.rfl

theorem agree [Fintype L] [Fintype R] (hs : D.stores P π.sample M z)
    (X : L → ι → Bool) (s : Scale) (n T : ℕ) (l : List (Letter R B))
    (r : State ι Q σ) (hl : M.here P π z l = Macro.start r) (hr : r.positive) :
    D.words X s n T r =
      M.archive P π z X (D.log P M π z).fresh s n T l := by
  have ht : (D.now r).time = l.length := (D.replay P M π z hs l r hl hr).1
  rw [words, ht]
  refine records_causal _ _ _ _ _ _ ?_ (D.agree_fresh P M π z hs l r hl hr)
  exact fun j hj => (D.inclusive P M π z hs l r hl hr j hj).1

end
end SFM.InformationCost.Source
