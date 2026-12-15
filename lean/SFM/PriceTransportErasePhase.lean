module
public import SFM.InternalPriceCanonical
public import SFM.SparseDesignFunding

/-! # Completing undefined phases on inactive rows -/

@[expose] public section
namespace SFM.InternalPrice.Install.Lookup
open Finset FiniteMenu FiniteMenu.Catalogue BaseField
open scoped Classical
noncomputable section

variable {n : ℕ} {α ι : Type} [DecidableEq α]
    {A : ι → Finset α} {proj : Finset α → Addr n}
    {l : List (Addr n)} {a : List (Instruction α ι)}
    (L : Lookup A proj a l)

def safe (I : Instruction α ι) :=
  if I.phase (L.phase I) then L.phase I else
    (nonempty_of_sum_ne_zero (I.board.lottery.mass.trans_ne one_ne_zero)).choose

theorem valid (I : Instruction α ι) : I.phase (L.safe I) := by
  unfold safe
  split
  · assumption
  · exact (nonempty_of_sum_ne_zero (I.board.lottery.mass.trans_ne one_ne_zero)).choose_spec

theorem same {I : Instruction α ι} (hI : I.anchor ∈ a) : L.safe I = L.phase I :=
  ite_eq_left (L.legal I hI)

def filled : Lookup A proj a l where
  phase := L.safe
  legal I _ := L.valid I
  paid I hI := by rw [L.same hI]; exact L.paid I hI

variable {B Z : Type} [Fintype B] [DecidableEq B] [Fintype Z]
    {R : Scene α ι B Z} {u : List ι} (T : R.Design u)

theorem agree (h : T.acts ⊆ a) (f : Finset α → ℝ) (P : Finset α) :
    T.M f P L.safe = T.M f P L.phase ∧ T.L f L.safe = T.L f L.phase := by
  have aux (J : List (Instruction α ι)) (hj : J ⊆ T.initial) :
      measuredBill R.atom f (stored L.safe) J = measuredBill R.atom f (stored L.phase) J := by
    unfold measuredBill
    apply congrArg List.sum
    apply List.map_congr_left
    intro I hi
    have ha : I.anchor ∈ a := h (List.mem_map_of_mem (hj hi))
    simp only [stored,L.same (show I.anchor.anchor ∈ a by rwa [I.anchor_anchor])]
  constructor
  · rw [Scene.Design.M,Scene.Design.M,aux T.collection
      (fun _ hi => List.mem_append_right _ (List.mem_append_left _ hi))]
  · rw [Scene.Design.L,Scene.Design.L,Scene.Design.acts,
      measuredBill_anchor,measuredBill_anchor,aux _ (List.Subset.refl _)]

end
end SFM.InternalPrice.Install.Lookup

namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity BaseField InternalPrice FiniteMenu FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (Y : R.Plans P) (Q : Strips.Decisions A Y)
  (j : Entries V κ n) (i : R.Groups j)
  (S : Sparse.Subdivision s b) (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1)
  (hs : Fintype.card α ≤ n) (x t : Rows (n^2) → Fin (R.phaseCount j i))
  {a : List (Instruction α P.Index)} {proj : Finset α → Addr n} {paid : List (Addr n)}
  (L : Install.Lookup P.layout.A proj a paid)

theorem safe_winner (w : Rows (n^2)) (o : Ω)
    (hA : 0 < (R.windows P A Y Q j i).prob w →
      (R.sparseJob P A Y Q j i S hc hs x t w).T.acts ⊆ a)
    (hw : R.Winner P A Y Q j i S hc hs x t L.phase w o) :
    R.Winner P A Y Q j i S hc hs x t L.safe w o := by
  intro hn
  have hp : 0 < (R.windows P A Y Q j i).prob w := by
    change ¬ ∀ u ∈ A.ν.support, (Y j).survey.bill (Sparse.oracle A u) i w = 0 at hn
    change 0 < (Q j).prob i w
    rw [Plan.Decision.prob,ite_eq_right hn]
    exact (BaseField.activation_range _ _ _).1
  let J := R.sparseJob P A Y Q j i S hc hs x t w
  let pre := priorAtoms P.layout.A (R.height j i) i.2 w P.layout.q
  let f := (A.V o).f
  have hg := L.agree J.T (hA hp) f pre
  change (Y j).probability i w (Competitor.table P.layout.A f) ((Q j).ticket i w) *
    (J.T.M f pre L.safe + J.T.L f L.safe / (b:ℝ)^2) ≤ _
  rw [hg.1,hg.2]
  exact hw hn

end
end SFM.LiveProgress.Reset.Design
