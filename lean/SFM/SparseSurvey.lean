module
public import SFM.SparseMesh
public import SFM.SparseProfile
import Mathlib.Tactic.Positivity

/-!
# A concrete survey and its queries

There are two families per retained fold. Their windows cover all
nonzero threshold cells. Only windows with a supported label in the
enlargement need any strip queries. Strip subdivisions depend only on
the public geometry, before any oracle values or input law.
-/

@[expose] public section
namespace SFM.Sparse.Parity
open Finset Widths Folds
noncomputable section

abbrev Families (K : ℕ) := Fin K × Fin 2
abbrev Rows (m : ℕ) := Fin (m + 1)

variable {ι : Type*} {q : ι → ℝ} {φ : ℕ → ι → ℝ} {K m k : ℕ}
  {R : ℕ → ℝ} {h : ℕ → ℕ} {ζ δ : ℝ} {D : Finset ι}

structure Deck (q : ι → ℝ) (φ : ℕ → ι → ℝ) (K m : ℕ) (h : ℕ → ℕ)
    (R : ℕ → ℝ) (ζ : ℝ) (D : Finset ι) : Prop where
  bands : ∀ j < K, Bands q (φ j) m (h j) (R j) ζ
  fixed : ∀ j < K, ∀ i ∉ D, φ j i = R j / 4

def factor (k h : ℕ) := 4 * k * (Nat.clog 2 (4*h) + 1) + 1

structure Plan (q : ι → ℝ) (φ : ℕ → ι → ℝ) (K m : ℕ) (h : ℕ → ℕ)
    (R : ℕ → ℝ) (ζ : ℝ) (D : Finset ι) (δ : ℝ) (k : ℕ) where
  deck : Deck q φ K m h R ζ D
  strips : Families K → Rows m → List (ℝ × ℝ)
  valid : ∀ i j, Window (points m (h i.1) (R i.1) ζ) q (φ i.1) (R i.1/4)
    δ (lo (R i.1) i.2 j) (hi (R i.1) i.2 j) (strips i j)
  length : ∀ i j, (strips i j).length ≤
    (2 * (localSet D q (R i.1) i.2 j).card + 2) * factor k (h i.1)

theorem Deck.plan (B : Deck q φ K m h R ζ D) (hk : 0 < k)
    (hδ : 0 ≤ δ) (ha : 1 ≤ δ * (k:ℝ)) :
    Nonempty (Plan q φ K m h R ζ D δ k) := by
  choose S hS using fun (i : Families K) (j : Rows m) =>
    (B.bands _ i.1.isLt).subdivision i.2 j D (B.fixed _ i.1.isLt) hk hδ ha
  exact ⟨B, S, fun i j => (hS i j).1, fun i j => (hS i j).2⟩

namespace Plan

variable (P : Plan q φ K m h R ζ D δ k)

def survey : Survey K q φ δ (Families K) (fun _ => Rows m) where
  fold i := i.1
  retained i := i.1.isLt
  grid j := points m (h j) (R j) ζ
  levels j hj := (P.deck.bands j hj).grid
  lo i j := Parity.lo (R i.1) i.2 j
  hi i j := Parity.hi (R i.1) i.2 j
  radius i := R i.1 / 4
  strips := P.strips
  window := P.valid
  cover := by
    intro j hj y hy hn
    obtain ⟨⟨p,u⟩,⟨hl,hu⟩,unique⟩ := (P.deck.bands _ hj).cover hy hn
    refine ⟨⟨(⟨j,hj⟩,p),u⟩, ⟨rfl,hl,hu⟩, ?_⟩
    rintro ⟨⟨⟨j',hj'⟩,p'⟩,u'⟩ ⟨he,h1,h2⟩
    change j' = j at he
    subst j'
    have eq := unique (p',u') ⟨h1,h2⟩
    cases eq
    rfl

theorem queries (i : Families K) :
    ∑ j ∈ occupied D q (R i.1) m i.2, (P.strips i j).length ≤
      4 * D.card * factor k (h i.1) :=
  strip_count (P.deck.bands _ i.1.isLt).positive i.2 (P.length i)

theorem strip (i : Families K) (j : Rows m) {z : ℝ × ℝ} (hz : z ∈ P.strips i j) :
    Strip q (φ i.1) z.1 z.2 :=
  (window_strip (P.valid i j) hz).2.2

theorem occupied_left [Fintype ι] [DecidableEq ι]
    (i : Families K) (j : Rows m) {z : ℝ × ℝ} (hz : z ∈ P.strips i j)
    {x : ι} (hx : x ∈ Strip.left q (φ i.1) z.1 z.2) :
    x ∈ localSet D q (R i.1) i.2 j :=
  left_hit (P.valid i j) hz (P.deck.fixed _ i.1.isLt)
    (P.deck.bands _ i.1.isLt).bound hx

theorem blank [Fintype ι] [DecidableEq ι] (f : Finset ι → ℝ) (i : Families K)
    {j : Rows m} (hj : j ∉ occupied D q (R i.1) m i.2) :
    P.survey.bill f i j = 0 := by
  have he : localSet D q (R i.1) i.2 j = ∅ :=
    not_nonempty_iff_eq_empty.mp fun h' => hj (mem_filter.mpr ⟨mem_univ _,h'⟩)
  exact empty_bill (P.valid i j) (P.deck.fixed _ i.1.isLt)
    (P.deck.bands _ i.1.isLt).bound he f

theorem bills [Fintype ι] [DecidableEq ι] (f : Finset ι → ℝ) (i : Families K) :
    (∑ j ∈ occupied D q (R i.1) m i.2, P.survey.bill f i j) =
      ∑ j, P.survey.bill f i j :=
  sum_subset (subset_univ _) fun _ _ hj => P.blank f i hj

end Plan

theorem families_card (K : ℕ) : Fintype.card (Families K) = K * 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

end
end SFM.Sparse.Parity
