module

public import SFM.FilterBirthVisit
public import SFM.InformationCostArchive

/-!
# Birth calibration as an ordinary finite-prior row check

The row test uses weights through the current node, including the
graph batch just installed at that node. The test does not require a
continuation policy or the result of its own outgoing observation.
-/

@[expose] public section
namespace SFM.FilterBirth
open Finset Movement Resample Information Ticks Budget InformationCost Prior RelativeGain
open scoped Classical
noncomputable section

variable {I L V T : Type*} [Fintype I] [Fintype L] [Fintype V]
  (X : L → I → Bool) (z : Bool → L) (s : Scale) (n : ℕ) (W : ℕ → I → ℝ)

def rowStar (d : ℝ) (b : Bool) (t : ℕ) (i : I) :=
  ∑ j, flag (fun y => (∃ k, k ≤ t ∧ rowEligible X (W k) d j (z b)) ∧
    X j y ≠ X (z b) y) i

def rowGraphLoad (d : ℝ) (t : ℕ) (i : I) : ℝ :=
  Crossing.crossing (fun j => X j i) (rowGraph X W d (t+1)).val

def rowFails (t : ℕ) (i : I) :=
  ∃ l ∈ (univ : Finset (Levels n)),
    bound s * unit l < rowGraphLoad X W (unit l) t i ∨
    bound s * unit l < rowStar X z W (unit l) false t i ∨
    bound s * unit l < rowStar X z W (unit l) true t i

theorem replay (row : V → I) (H : History V T) (a : V) (t : ℕ)
    (hw : ∀ d j, j ≤ t → eligible H (bits row X) d j a = rowEligible X (W j) d) :
    fails H (bits row X) z s n t a ↔ rowFails X z s n W t (row a) := by
  have hg (d) : graphLoad H (bits row X) d t a = rowGraphLoad X W d t (row a) := by
    rw [graphLoad, rowGraphLoad, replay_graph X W row H (fun j hj => hw d j (by omega))]
    rfl
  have hs (d b) : star H (bits row X) d (z b) t a = rowStar X z W d b t (row a) := by
    apply sum_congr rfl
    intro i _
    have he : approached H (bits row X) d (z b) i t a ↔
        ∃ j, j ≤ t ∧ rowEligible X (W j) d i (z b) :=
      exists_congr fun j => and_congr_right fun hj => by rw [hw d j hj]
    simp only [flag, he, bits]
    split_ifs <;> rfl
  simp only [fails, rowFails, hg, hs]

end
end SFM.FilterBirth

namespace SFM.FilterBirth
open Finset Movement Resample Information Ticks Budget InformationCost Prior RelativeGain
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y I B σ τ L ε : Type} {S : List Q → Type}
    [Fintype I] [Fintype B] [Fintype R] [Fintype L]
    (P : Kernels.Problem Ω Code Q A R Y S)
    (π : Kernels.Law Ω I) (z : σ) (X : L → I → Bool) (c : Bool → L) (s : Scale) (n T : ℕ)

theorem rule (F : Rule I Q R Y B σ S) (a : Point I R B T) {t : ℕ} (ht : t ≤ T) :
    fails (ruleHistory P F π z T) (bits Prod.fst X) c s n t a ↔
      rowFails X c s n (prefixWeights P F π z ((List.ofFn a.2).take t)) t a.1 := by
  apply replay
  intro d j hj
  rw [prefixWeights, List.take_take, min_eq_left hj]
  exact eligible_by_rows P F π z X T a (hj.trans ht) d

variable (D : Source I Q σ ε) (M : Macro I Q R Y B σ τ S)

/-- A ready state contains the exact inclusive test for each candidate
input. Its definition inspects only the host memory and the current row
weights. -/
def atNode (r : State I Q σ) :=
  rowFails X c s n (D.now r).weight (D.now r).time

theorem replay_node (hs : D.stores P π.sample M z)
    (l : List (Letter R B)) (r : State I Q σ)
    (hl : M.here P π z l = Macro.start r) (hr : r.positive)
    (a : Point I R B T) {t : ℕ} (ht : t ≤ T) (ha : (List.ofFn a.2).take t = l) :
    fails (M.history P π z T) (bits Prod.fst X) c s n t a ↔ atNode X c s n D r a.1 := by
  have hh : l.length = t := by rw [← ha, List.length_take, List.length_ofFn, min_eq_left ht]
  have hh' : (D.now r).time = t := (D.replay P M π z hs l r hl hr).1.trans hh
  rw [atNode, hh']
  apply replay
  intro d j hj
  have hj' : j ≤ l.length := hj.trans_eq hh.symm
  have ht' : l.take j = (List.ofFn a.2).take j := by rw [← ha, List.take_take, min_eq_left hj]
  rw [(D.inclusive P M π z hs l r hl hr j hj').1, ht']
  exact eligible_by_rows P _ π _ X T a (hj.trans ht) d

end
end SFM.FilterBirth
