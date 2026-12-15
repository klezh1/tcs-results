module
public import SFM.FilterPrimaryBill

/-!
# Trial quality for augmented physical scans

The threshold, the importance law, and its mass all use the original
public mask readings. A separate phase merely chooses an offset for
the augmented mesh. The greedy vector used to analyze that mesh is
the actual restricted reference scan.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot
open Widths Folds SignBase FiniteMenu
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (v : Direction (Fintype.card V) d) {j : ℤ}
  (x : Region (width v) j P.layout.q) (hA : 0 < A)
  (C : Cell v j) {f : Finset α → ℝ} (hf : IsSubmodular f)
  (hlt : lo (width v) j < hi (width v) j)

include hA hf in
theorem primary_mean :
    let φ := pull R.bank (plateau d) (lift P) v
    let T := Competitor.table P.layout.A f
    sweep (points d) (lo (width v) j) (hi (width v) j) (Folds.profile T P.layout.q φ) ≤
        R.primaryBudget P v j f ∧
      (joint (thresholdLaw C.left C.right hlt) (shifts (phases_pos d))).mean
        (R.primaryBill P v x A f) ≤ 4 * R.primaryBudget P v j f := by
  let h := width v
  let l := labels h j P.layout.q
  let φ := pull R.bank (plateau d) (lift P) v
  let T := Competitor.table P.layout.A f
  have ht : IsSubmodular T := Competitor.table_submodular P.layout.A hf P.members_disjoint
  have hgrid := R.mesh_grid P v
  have G : Grid (points d) (P.layout.q ∘ l) (φ ∘ l) :=
    ⟨hgrid.nonempty,fun i => hgrid.plus (l i),fun i => hgrid.minus (l i)⟩
  have hm := FilterPilot.ramp
    (v := (R.bank v.1).raw v.2.1 ∘ lift P ∘ l) ((R.primary_batch P v hA).restrict l)
    (minor_submodular _ ht _) (minor_empty _ _ _) (price_base P.layout x hf)
    (price_attains P.layout x f) (plateau_pos d).le (plateau_lt d) (Repair.Dyadic.unit_pos d)
    (fun i => (R.bank v.1).raw_range (span_pos (Repair.Dyadic.unit_pos d) _).le
      v.2.1 (lift P (l i)))
    (Nat.le_of_lt_succ v.2.2.isLt) G C.left C.right hlt (.inl (some (v.1,v.2.1))) rfl
  rw [difference v j] at hm
  have hs := restricted_sweep (pull_bound R.bank (lift P) (plateau_pos d).le (plateau_lt d)
    (Repair.Dyadic.unit_pos d) v) j T P.layout.q (points d)
  exact ⟨hs.symm.le.trans hm.1,hm.2⟩

variable {r b K : ℕ}

include hA hf in
theorem primary_quality
    (hp : 0 < sweep (points d) (lo (width v) j) (hi (width v) j)
      (Folds.profile (Competitor.table P.layout.A f) P.layout.q (pull R.bank (plateau d) (lift P) v)))
    (D : PublicDraw (Fin r → ℝ × Fin (phases d)) K)
    (hd : (BaseField.primary (Competitor.table_submodular P.layout.A hf P.members_disjoint)
      P.layout.q (pull R.bank (plateau d) (lift P) v)
      C.left C.right hlt (phases_pos d) hp).Covers b)
    (hD : D.abstractLaw = trials ((BaseField.primary
      (Competitor.table_submodular P.layout.A hf P.members_disjoint) P.layout.q
      (pull R.bank (plateau d) (lift P) v) C.left C.right hlt (phases_pos d) hp).publicDraw hd) r) :
    Trial.Quality D (BaseField.primary (Competitor.table_submodular P.layout.A hf P.members_disjoint)
      P.layout.q (pull R.bank (plateau d) (lift P) v) C.left C.right hlt (phases_pos d) hp) b
        (R.primaryBill P v x A f) (4 * R.primaryBudget P v j f) := by
  obtain ⟨he,hm⟩ := R.primary_mean P v x hA C hf hlt
  exact Trial.quality_of_law D hd hD (mul_pos (by norm_num) (hp.trans_le he))
    (fun t _ => R.primary_bill_nn P v x hA hf t) hm

end
end SFM.LiveProgress.Reset.Design
