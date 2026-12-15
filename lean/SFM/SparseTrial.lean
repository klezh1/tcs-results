module
public import SFM.SparseSides
public import SFM.SparseAtoms
public import SFM.LiveProgressPressure
import Mathlib.Tactic.Positivity

/-!
# A live sparse trial from one fold, its actual strips and a recorded sampler

The tree hypotheses concern the birth components and surviving slabs.
No geometric assertion is required of unobserved reports. The proof
pulls each positive record back to its two sampled lists, then uses
the actual strip comparisons and tile anchors there.
-/

@[expose] public section
namespace SFM.Sparse
open Finset Slab PressureAssembly RestrictionAudit LiveProgress
noncomputable section

variable {χ α ι σ : Type*} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] {D : Layout α ι σ}
  {s : Budget.Scale} {E : Finset χ} {lift : ι ↪ χ} {r : ℝ}
  {d₀ d : α → α → ℝ} {p₀ : ι → ℝ}

/-- Connectivity and size are required only in surviving treated slabs.
The exposure condition is vacuous at low coefficients. -/
structure Atoms (s : Budget.Scale) (D : Layout α ι σ) (d₀ d : α → α → ℝ)
    (p₀ : ι → ℝ) (lift : ι ↪ χ) (E : Finset χ) (r : ℝ) : Prop where
  component : ∀ i, D.leader i ∈ D.treated → Connected (D.A i) d₀ (s.p (-31680000))
  small : ∀ i, D.leader i ∈ D.treated → ((D.A i).card : ℝ) ≤ s.p 32000
  off : ∀ i, D.leader i ∈ D.treated →
    ∀ x ∈ D.A i, ∀ y ∈ D.A i, d₀ x y ≤ s.p (-31680000) → d x y ≤ 2 * d₀ x y
  exposed : s.p (-960000) < r → ∀ i, lift i ∉ E → ∀ j, D.leader j ∈ D.treated →
    20 * s.p (-31360000) ≤ |p₀ i - p₀ j|
  ordinary : ∀ i j, 9 * |p₀ i - p₀ j| ≤ 10 * (d (D.leader i) (D.leader j) + s.p (-31360000))

namespace Atoms

variable (h : Atoms s D d₀ d p₀ lift E r)
include h

theorem tree (i : ι) :
    Probe.TreeBound (D.A i) (D.leader i) d (treeCost s) := by
  by_cases hi : D.leader i ∈ D.treated
  · exact (h.component i hi).bound (D.inside i) (h.small i hi) (h.off i hi)
  rw [D.outside_slab i (D.inside i) hi]
  exact singleton_tree (s.nn _)

theorem single {i : ι} (hr : s.p (-960000) < r) (hi : lift i ∉ E) :
    D.A i = {D.leader i} := by
  apply D.outside_slab i (D.inside i)
  intro ht
  have hd := h.exposed hr i hi i ht
  rw [sub_self, abs_zero] at hd
  linarith only [hd, s.positive (-31360000)]

theorem pair {i j : ι} (hi : lift i ∉ E) (hd : 0 ≤ d (D.leader i) (D.leader j)) :
    (Probe.TreeBound (D.A i) (D.leader i) d (treeError s r) ∧
     Probe.TreeBound (D.A j) (D.leader j) d (treeError s r)) ∨
    (D.A i = {D.leader i} ∧ Probe.TreeBound (D.A j) (D.leader j) d
      (d (D.leader i) (D.leader j) / 5)) := by
  rcases le_or_gt r (s.p (-960000)) with hr | hr
  · rw [treeError, ite_eq_left hr]
    exact Or.inl ⟨h.tree i, h.tree j⟩
  refine Or.inr ⟨h.single hr hi, ?_⟩
  by_cases hj : D.leader j ∈ D.treated
  · exact tree_mono (h.tree j) (distant (h.exposed hr i hi j hj) (h.ordinary i j))
  rw [D.outside_slab j (D.inside j) hj]
  exact singleton_tree (by positivity)

end Atoms

variable {β Ω I W U : Type*} [LinearOrder β]
  {order : α ↪ β} {t : Slab.Scale ι} {A : Frame D order t Ω} {B : A.Windows W}
  [Fintype I] [Fintype W] [DecidableEq W] {J : I → Type*}
  {T : Tests U} {h : A.Positive} {S : ∀ i, A.Setting (J i)}
  {γ δ Y : Type} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] [Fintype Y]
  {L : Side α ι W γ} {R : Side α ι W δ} {N : ℕ} {g : ℝ}
  {l : χ → χ → ℝ} {x : χ → ℝ} {n k : ℕ} {a ε ζ C : ℝ}
  {he : E.Nonempty} {raw : ι → ι → ℝ} {u v : W → ℝ}

/-- A single trial, with its exact explicit coefficient. -/
theorem trial [Fintype χ] [DecidableEq χ]
    (P : B.Recording h S L R Y N g) (launch : P.Launch s T)
    (hn : s.n ≤ N) (hg : 0 ≤ g)
    (f : Fold E he l a ε ζ n x) (ha : a ≤ 1) (hk : k < n)
    (c : Clearance s (period ζ n k) C ε r)
    (b : Chart lift D.q raw (fun i j => A.distance (D.leader i) (D.leader j)) l r C)
    (atoms : Atoms s D d₀ A.distance p₀ lift E r)
    (masks : Masks L R D.leader D.q (phase ε ζ n x k ∘ lift) u v)
    (hs : r ^ 2 * (Eᶜ.card : ℝ) ≤ s.p (-16))
    (ht : ∀ i j, ∀ y ∈ L.tilesOf i j, ∀ z ∈ L.tilesOf i j,
      contract E he l (lift y) (lift z) ≤ period ζ n k / (1024 * loss C ε * C)) :
    B.SparseTrial s T h S (period ζ n k) (weight N (loss C ε) g) := by
  have hop := masks.opposed f ha hk c b
  have hdiam := masks.diameter f ha hk c b ht
  have hN : 0 < N := by exact_mod_cast zero_lt_one.trans_le (s.one_le.trans hn)
  have hC := zero_le_one.trans (loss_ge c.factor c.positive c.less)
  refine .sample P launch (loss C ε) r (sep (period ζ n k) C ε r)
    (sep (period ζ n k) C ε r / 1024) (treeError s r)
    hN hg hC c.rate c.bound c.pos (div_nonneg c.pos.le (by norm_num)) (treeError_nn s r)
    (contact c.factor c.positive c.less c.rate).symm.le
    (masks.sizes f ha hk b.pseudo hs) ?_ ?_ ?_ (c.range hn) le_rfl
  · intro y hy
    obtain ⟨z,w,hi,hj⟩ := live_opposite (P.probe s) hy
    exact atoms.pair (masks.inside f ha hk b.pseudo hi) (c.pos.le.trans (hop _ z w _ hi _ hj))
  · intro y hy
    obtain ⟨z,w,hi,hj⟩ := live_opposite (P.probe s) hy
    exact hop _ z w _ hi _ hj
  · intro y hy
    obtain ⟨_,_,hi,_⟩ := live_opposite (P.probe s) hy
    exact BaseField.tile_close masks.anchors hdiam hi

end
end SFM.Sparse
