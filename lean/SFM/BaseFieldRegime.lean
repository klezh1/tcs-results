module

public import SFM.BaseFieldContactDeck
public import SFM.BaseFieldLive
public import SFM.FilterWindows
public import SFM.InformationCostLargeInteger

/-!
# Pressure regime and retained trees on the actual clock lists

A mode bit suffices for each family of equal contact radii. In the
high-complexity case the filter bound handles all labels. In the other
case every cell supplies its own finite anchor set.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot
open Widths RestrictionAudit InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α β W : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] [Fintype W] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (U : Frame P.layout r (scale P k) Ω)
  (v : Direction (Fintype.card V) d) (index : W → CellIndex v)
  (Z : ∀ a, R.offerAt P U ⟨v,index a⟩)
  (x : ∀ a, Region (width v) (index a) P.layout.q)
  (hA : 0 < A) (phase : W → Fin (phases d))
  (T : ∀ a, (R.scenes P U (fun b => ⟨v,index b⟩) Z x hA phase a).Design
    (block P.layout (width v) (index a)))
  (D : Deck T P.leader)
  (h : U.Positive)

theorem primary_trees (hr : P.OnRows U)
    (hk : ∀ w, ¬ Current.Active.omitted (H := H) (width v) (index w)) :
    let B := (R.field P U (fun w => ⟨v,index w⟩) Z).windows U
    RetainedTrees s (B.tables h) D.left.side P.leader U.distance (width v) ∧
    RetainedTrees s (B.tables h) D.right.side P.leader U.distance (width v) := by
  intro B
  constructor
  · apply hr.kept B h D.left.side (fun w => (index w).val) _ hk
    intro w u i hi
    exact (mem_block P.layout i).mp ((D.left_mem u w i).mp hi).1
  · apply hr.kept B h D.right.side (fun w => (index w).val) _ hk
    intro w u i hi
    exact (mem_block P.layout i).mp ((D.right_mem u w i).mp hi).1

omit [DecidableEq α] in
private theorem regime_radius (hs : Large s n) (hα : Fintype.card α ≤ n) :
    4 * ((Nat.clog 2 (univ : Finset α).card : ℝ) + 1) ≤ 4 * s.p 1 := by
  rw [card_univ]
  have hh : Nat.clog 2 (Fintype.card α) + 1 ≤ overhead n :=
    (Nat.add_le_add_right (Nat.clog_mono_right 2 hα) 1).trans (by
      simpa using hs.clog (a := 1) (by decide))
  have h' : (Nat.clog 2 (Fintype.card α) : ℝ) + 1 ≤ (overhead n : ℝ) := by exact_mod_cast hh
  exact mul_le_mul_of_nonneg_left (h'.trans hs.unit_cost) (by norm_num)

private theorem regime_budget (s : Budget.Scale) :
    16 * s.p 17 * (4 * s.p 1) ≤ s.p 10 ^ 2 := by
  rw [show 16 * s.p 17 * (4 * s.p 1) = 64 * (s.p 17 * s.p 1) by ring,s.mul,sq,s.mul]
  change 64 * s.p 18 ≤ s.p 20
  linarith only [s.nn 18,s.step_le (show (18:ℤ) < 19 by decide),
    s.step_le (show (19:ℤ) < 20 by decide)]

variable {j : ContactIndex n} {a : W → ℝ}
  (hc : ∀ w, R.Contact P U ⟨v,index w⟩ (Z w) j (a w))
include hc

theorem primary_regime (hs : Large s n) (hα : Fintype.card α ≤ n)
    (hr : P.OnRows U) (hB : 16384 * contactFactor d * s.p 64 * distortion V ≤ A)
    (hd : Crowded H) (i : W)
    (hm : ∀ w, Two s (a w) (contactScale j) ↔ Two s (a i) (contactScale j))
    (hcros : s.p (-32000065) ≤ contactScale j →
      Crossings s (((R.field P U (fun w => ⟨v,index w⟩) Z).windows U).tables h)
        univ U.distance (contactScale j) (s.p 17)) :
    Regime s ((R.field P U (fun w => ⟨v,index w⟩) Z).windows U) h D.left.side D.right.side
      (a i) (contactScale j) (s.p 10) := by
  by_cases ht : Two s (a i) (contactScale j)
  · obtain ⟨y,_,_⟩ := (hc i).witness
    exact .dense ht univ (s.p 17) (4 * s.p 1) ⟨P.leader y,mem_univ _⟩ (fun _ => mem_univ _)
      D.right.anchored (R.primary_tiles P U v index Z x hA phase T D hc hr hB).2
      (hcros (hc i).lower) (regime_radius hs hα) (regime_budget s)
  · exact .sparse ht (R.primary_sparse_anchors P U v index Z x hA phase T D hc hd
      (fun w h' => ht ((hm w).mp h')))

end
end SFM.LiveProgress.Reset.Design

