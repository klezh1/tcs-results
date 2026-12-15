module
public import SFM.SparseActivation
import Mathlib.Tactic.Positivity

/-!
# Public dyadic probabilities and exact strip counts

A decision may use any accepted strip chosen by the trial mechanism.
Only acceptance and the dyadic tests at the selected strip need to be
common throughout the retained fiber. Windows with a zero bill may be
skipped.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset Widths Folds
noncomputable section

variable {ι Ω : Type*} {q : ι → ℝ} {K m k : ℕ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {D : Finset ι} {φ : ℕ → ι → ℝ} {ζ δ : ℝ}
  (P : Plan q φ K m h R ζ D δ k) (i : Families K) (u : Rows m)

/-- The integer lengths of the strips sum to 4h ticks. -/
theorem mesh_count : (P.strips i u).length ≤ 4 * h i.1 := by
  have B := P.deck.bands _ i.1.isLt
  have he := sum_le_sum (s := univ) fun j _ => P.size_ge i u j
  rw [P.size_sum, B.period, sum_const, card_univ, nsmul_eq_mul] at he
  have hc : Fintype.card (P.Ticket i u) = (P.strips i u).length := Fintype.card_fin _
  rw [hc] at he
  exact_mod_cast (mul_le_mul_iff_left₀ B.tick).mp he

theorem count_min (hu : u ∈ occupied D q (R i.1) m i.2) :
    (P.strips i u).length ≤
      4 * min (localSet D q (R i.1) i.2 u).card (4 * h i.1) * factor k (h i.1) := by
  have hpos : 0 < factor k (h i.1) := Nat.succ_pos _
  rcases le_total (localSet D q (R i.1) i.2 u).card (4 * h i.1) with hh | hh
  · rw [min_eq_left hh]
    have hp := card_pos.mpr (mem_filter.mp hu).2
    exact (P.length i u).trans (Nat.mul_le_mul_right _ (by omega))
  · rw [min_eq_right hh]
    exact (P.mesh_count i u).trans ((Nat.le_mul_of_pos_left _ (by decide :
      0 < 4)).trans (Nat.le_mul_of_pos_right _ hpos))

variable [Fintype ι] [DecidableEq ι]

/-- The only unknowns compared by the rounding step are sums of
lengths times measured strip masses, and a single scaled strip mass. -/
structure Same (f g : Finset ι → ℝ) (j : P.Ticket i u) : Prop where
  accept : P.acceptable i u f j ↔ P.acceptable i u g j
  dyadic : ∀ d : ℕ, d ≤ cutoff (h i.1) →
    (2 * R i.1 * P.mass i u f j ≤ 2^d * P.survey.bill f i u ↔
     2 * R i.1 * P.mass i u g j ≤ 2^d * P.survey.bill g i u)

theorem Same.prob {P : Plan q φ K m h R ζ D δ k} {i : Families K} {u : Rows m}
    {f g : Finset ι → ℝ} {j : P.Ticket i u} (hs : P.Same i u f g j) :
    P.probability i u f j = P.probability i u g j :=
  BaseField.activation_congr hs.dyadic

theorem zero_mass {f : Finset ι → ℝ} (hf : IsSubmodular f)
    (hb : P.survey.bill f i u = 0) (j : P.Ticket i u) :
    P.mass i u f j = 0 := by
  have hh := P.covers i u hf j
  rw [hb,mul_zero] at hh
  exact le_antisymm (nonpos_of_mul_nonpos_right hh
    (mul_pos zero_lt_two (P.deck.bands _ i.1.isLt).positive)) (P.mass_nn i u hf j)

theorem same_blank {f g : Finset ι → ℝ} (hf : IsSubmodular f) (hg : IsSubmodular g)
    (hu : u ∉ occupied D q (R i.1) m i.2) (j : P.Ticket i u) :
    P.Same i u f g j := by
  have hf' := P.blank f i hu
  have hg' := P.blank g i hu
  have hz := P.zero_mass i u hf hf' j
  have hz' := P.zero_mass i u hg hg' j
  constructor
  · simp only [acceptable,hf',hg',hz,hz']
  · intro d _
    simp only [hf',hg',hz,hz']

/-- A common sample and its comparison transcript, for each window.
The reference input is used solely to name the common probability. -/
structure Decision (V : Finset Ω) (f : Ω → Finset ι → ℝ) where
  ref : Ω
  valid : ref ∈ V
  ticket : ∀ i u, P.Ticket i u
  accept : ∀ i u, P.acceptable i u (f ref) (ticket i u)
  readings : ∀ o ∈ V, ∀ i u, P.Same i u (f ref) (f o) (ticket i u)

/-- Construction when all possible strip trials are compared. It is
also possible to use only the chosen strip via the Decision fields. -/
theorem decide_all {V : Finset Ω} {f : Ω → Finset ι → ℝ}
    (hv : V.Nonempty) (hf : ∀ o ∈ V, IsSubmodular (f o))
    (hs : ∀ x ∈ V, ∀ y ∈ V, ∀ i, ∀ u ∈ occupied D q (R i.1) m i.2, ∀ j,
      P.Same i u (f x) (f y) j) : Nonempty (P.Decision V f) := by
  obtain ⟨o,ho⟩ := hv
  choose j hj using fun i u => P.exists_ticket i u (hf o ho)
  refine ⟨o,ho,j,hj,?_⟩
  intro y hy i u
  by_cases hu : u ∈ occupied D q (R i.1) m i.2
  · exact hs o ho y hy i u hu (j i u)
  · exact P.same_blank i u (hf o ho) (hf y hy) hu _

namespace Decision

variable {P : Plan q φ K m h R ζ D δ k} {V : Finset Ω} {f : Ω → Finset ι → ℝ}
  (A : P.Decision V f)

open scoped Classical in
/-- A row of zero mass throughout the retained fiber contributes no
pressure and need not be activated. The test uses only a vanishing
condition, so the public comparisons determine this choice. -/
def prob (i : Families K) (u : Rows m) :=
  if ∀ o ∈ V, P.survey.bill (f o) i u = 0 then 0
  else P.probability i u (f A.ref) (A.ticket i u)

theorem range (i : Families K) (u : Rows m) : 0 ≤ A.prob i u ∧ A.prob i u ≤ 1 := by
  rw [prob]
  split
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨(BaseField.activation_range _ _ _).1.le,(BaseField.activation_range _ _ _).2⟩

theorem exposure {o : Ω} (ho : o ∈ V) (hf : IsSubmodular (f o)) (i : Families K) (u : Rows m) :
    P.survey.bill (f o) i u / 2 ≤ 2 * R i.1 * A.prob i u * P.mass i u (f o) (A.ticket i u) ∧
    2 * R i.1 * A.prob i u * P.mass i u (f o) (A.ticket i u) ≤ P.survey.bill (f o) i u := by
  have hs := A.readings o ho i u
  rw [prob]
  split
  · next hz => simp only [hz o ho,zero_div,mul_zero,zero_mul,le_refl,and_self]
  · rw [hs.prob]
    exact P.exposure i u hf (hs.accept.mp (A.accept i u))

end Decision

end
end SFM.Sparse.Parity.Plan
