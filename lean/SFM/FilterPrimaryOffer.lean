module
public import SFM.FilterPrimarySupport

/-!
# From coded primary words to a common physical offer

The hidden failure event is a property of the word and one row.
Every inspected acceptance instead supplies a single threshold and
a single exponent valid on the entire retained support. A failed
word is already charged even if an accepted entry later proves useful.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design.Launch
open Finset CenterUpdate RelativeGain BaseField BaseField.Windows FilterMesh FilterPilot
open Widths FiniteMenu
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A L K : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] {R : Design H k n d} {P : H.Active α}
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
  {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : Global n} {D : Site ν f M.target l ρ P.layout}
  {U : D.Measurements r (scale P k)} {w : Window V d}
  (T : R.Launch P U w L K)

def failure (x : Region (width w.1) w.2 P.layout.q) (A : ℕ) (i : Fin K) (o : Ω) : Prop :=
  ∃ ho : o ∈ ν.support, (T.law o ho).failed (d+3) (R.primaryBill P w.1 x A (U.frame.V o).f)
    (4 * R.primaryBudget P w.1 w.2 (U.frame.V o).f) (T.word i) ≠ 0

theorem failure_rate (hA : 0 < A) (x : Region (width w.1) w.2 P.layout.q)
    (o : Ω) (ho : o ∈ ν.support) :
    (∑ i, T.draw.codes.law.p i * (if T.failure x A i o then 1 else 0)) ≤ (1/2 : ℝ)^L := by
  refine le_trans ?_ (T.quality hA x o ho).tail
  refine le_of_eq (sum_congr rfl fun i _ => congrArg (_ * ·) ?_)
  have he : T.failure x A i o ↔ (T.law o ho).failed (d+3)
      (R.primaryBill P w.1 x A (U.frame.V o).f)
      (4 * R.primaryBudget P w.1 w.2 (U.frame.V o).f) (T.word i) ≠ 0 :=
    ⟨fun ⟨_,h⟩ => h,fun h => ⟨ho,h⟩⟩
  rw [if_congr he rfl rfl]
  simp only [word,Profile.failed]
  split <;> rename_i hg <;> simp [hg]

theorem success (x : Region (width w.1) w.2 P.layout.q) (i : Fin K)
    (o : Ω) (ho : o ∈ ν.support) (h : ¬T.failure x A i o) :
    (T.law o ho).failed (d+3) (R.primaryBill P w.1 x A (U.frame.V o).f)
      (4 * R.primaryBudget P w.1 w.2 (U.frame.V o).f) (T.word i) = 0 :=
  by_contra fun h' => h ⟨ho,h'⟩

theorem has_accepted (x : Region (width w.1) w.2 P.layout.q) (i : Fin K)
    (o : Ω) (ho : o ∈ ν.support) (h : ¬T.failure x A i o) :
    ∃ a, T.accepted i a = true := by
  obtain ⟨a,ha,_⟩ := Trial.good_of_success (T.success x i o ho h)
  exact ⟨a,(T.informed i a o ho).mpr ha⟩

variable {i : Fin K} {a : Fin L} (ha : T.accepted i a = true)

theorem twice (i : Fin K) (a : Fin L) (o : Ω) (ho : o ∈ ν.support) :
    (T.law o ho).twice (T.word i a) =
      cost P.layout.q (pull R.bank (plateau d) (lift P) w.1) w.1
        (T.word i a).1 (Sparse.oracle U.frame o) := by
  change 2 * (hi (width w.1) w.2 - lo (width w.1) w.2) *
    Folds.profile (Sparse.oracle U.frame o) P.layout.q
      (pull R.bank (plateau d) (lift P) w.1) (T.word i a).1 = _
  rw [FilterMesh.difference]
  rfl

def offer : R.offerAt P U.frame w :=
  let ho := RelativeGain.Rows.nonempty ν
  let o := ho.choose
  let H := T.within i a
  T.cell.use_threshold (o₀ := o) (T.positive o ho.choose_spec) (T.same o ho.choose_spec)
    (T.word i a).1 H.1 H.2.1 H.2.2
    (((T.informed i a o ho.choose_spec).mp ha).trans_eq (T.twice i a o ho.choose_spec))

theorem probability (o : Ω) (ho : o ∈ ν.support) :
    (1:ℝ) / 2 ^ (T.offer ha).depth = (T.law o ho).p (d+3) (T.word i a) := by
  rw [(T.offer ha).exact o ho,Profile.p,T.twice]
  rfl

end
end SFM.LiveProgress.Reset.Design.Launch
