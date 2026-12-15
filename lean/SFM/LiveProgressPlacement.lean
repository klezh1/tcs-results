module

public import SFM.LiveProgressMaximum
public import SFM.PressureAssembly

/-!
# The global slack budget for a deterministic choice of insertions

The activation input to the permutation estimate must refer to the same
prior, orders, and lifts as the family used in the price estimate. This
module builds that input from the placement of the selected rectangles
in one of the family's orders. Only the locations of the blocks, the
probability law on activation patterns, and their encoding in that
setting need to be supplied. The normalized slack budget follows from
membership of the setting in the finite list.
-/

@[expose] public section
namespace SFM.LiveProgress

open Finset Interleave PressureAssembly Slab SlabSlack Competitor SampleGrid
open scoped Classical
noncomputable section

variable {α ι σ β Ω I W γ : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}

namespace Frame

variable {A : Frame D r t Ω}

/-- Data of a measured family of disjoint windows, before the two orders
are drawn. The unnormalized rectangle mass can vary by input. -/
structure Windows (A : Frame D r t Ω) (W : Type*) where
  pre : W → Finset α
  prob : W → ℝ
  nn : ∀ k, 0 ≤ prob k
  mass : W → Ω → ℝ

namespace Windows
variable (B : A.Windows W) (h : A.Positive)

def tables : Tables (↥A.ν.support) α ι W where
  atom := D.A
  f o := (A.V o).f
  submodular o := (A.V o).submodular
  X o := (A.V o).X
  pre := B.pre
  q k o := B.prob k / A.θ o
  nonneg k o := div_nonneg (B.nn k) (h o o.property).le
  H k o := B.prob k * B.mass k o / A.θ o

variable [Fintype W] [DecidableEq W] {J : I → Type*}
  (S : ∀ i, A.Setting (J i)) (v : W → List ι) (l u : W → List (List ι))

/-- A deterministic cut in each window is placed into a single setting.
The map from activations to the setting's tape is independent of the world.
It can encode a different finite type in each member of the catalog. -/
structure Placement where
  i : I
  order : List W
  nodup : order.Nodup
  full : order.toFinset = univ
  patterns : SlabSlack.Law (W → Bool)
  active : ∀ k ∈ order, ∑ a ∈ patterns.support,
    (if a k then patterns.prob a else 0) = B.prob k
  encode : (W → Bool) → J i
  valid : ∀ a ∈ patterns.support, encode a ∈ (S i).μ.support
  same : ∀ z, patterns.mean (fun a => z (encode a)) = (S i).μ.mean z
  pieces : ↥A.ν.support → (W → Bool) → W → List ι
  whole : ∀ o : ↥A.ν.support, ∀ a ∈ patterns.support,
    (order.map (pieces o a)).flatten = (S i).π o (encode a)
  blocks : ∀ o : ↥A.ν.support, ∀ a ∈ patterns.support, ∀ k ∈ order, a k = true →
    ∃ x y : List ι, pieces o a k = x ++ inserted (v k) (l k) (u k) ++ y ∧
      before (fun z => cover D.A (pieces o a z)) order k ∪ cover D.A x = B.pre k

variable [Fintype I] (s : Budget.Scale)

def activation (P : B.Placement S v l u) :
    Activation (B.tables h) (fun o => A.ν.prob o) v l u (A.maximum s S) where
  windows := P.order
  nodup := P.nodup
  full := P.full
  patterns := P.patterns.support
  weight := P.patterns.prob
  nonneg := P.patterns.nonneg
  total := P.patterns.mass
  marginal := B.prob
  active := P.active
  scale := fun o => A.θ o
  positive := fun o => h o o.property
  factor := fun _ _ => rfl
  normalized := fun o => (A.V o).normalized
  order := P.pieces
  lift := fun o a => (S P.i).b o (P.encode a)
  blocks := P.blocks
  covers := by
    intro o a ha
    have hp := partition_of_perm D ((S P.i).orders o o.property _ (P.valid a ha))
    change (A.V o).X ⊆ cover D.A _
    rw [P.whole o a ha, hp.full]
    exact subset_univ _
  disjoint := by
    intro o a ha
    rw [P.whole o a ha]
    exact (partition_of_perm D ((S P.i).orders o o.property _ (P.valid a ha))).pairwise _
  dominated := by
    intro o a ha
    rw [P.whole o a ha]
    exact lift_dominated D.A r (A.V o).submodular
      ((S P.i).prices o o.property _ (P.valid a ha))
  global := by
    refine le_trans (le_of_eq ?_) (A.setting_le s S P.i)
    unfold Setting.expected SlabSlack.Law.nav scaledMean
    conv_rhs => rw [← sum_coe_sort]
    refine Finset.sum_congr rfl ?_
    intro o _
    have he := P.same (fun j =>
      (A.V o).f (A.V o).X - ∑ x ∈ (A.V o).X, (S P.i).b o j x)
    exact congrArg (fun z => A.ν.prob o * (z / A.θ o)) he

variable [Fintype γ] [DecidableEq γ] (L : Side α ι W γ) (N : ℕ) (g : ℝ)

/-- This structure specifies the combinatorial geometry of one side.
Its last clause requires the list of settings to contain each placement,
without a bound on the resulting local or global slack. -/
structure Orientation : Prop where
  opposite : ∀ k, (v k).Pairwise fun i j => Disjoint (D.A i) (D.A j)
  moving : ∀ k π, (L.atoms π k).Pairwise fun i j => Disjoint (D.A i) (D.A j)
  separate : ∀ k π, Disjoint (cover D.A (L.atoms π k)) (cover D.A (v k))
  measured : ∀ k, ∀ o ∈ A.ν.support, ∀ π, B.mass k o =
    Interleave.mass (A.V o).f (B.pre k) (cover D.A (L.atoms π k)) (cover D.A (v k))
  size : ∀ i, L.size i + 1 ≤ N
  groups : ∀ k, ((L.groups k).length : ℝ) ≤ g
  count : ∀ k, (L.groups k).length ≤ N
  placements : ∀ π (left right : W → List (List ι)),
    (∀ k, left k ++ right k = L.order π k) → Nonempty (B.Placement S v left right)

omit [Fintype γ] in
theorem orientation_settings (P : B.Orientation S v L N g) :
    Nonempty (Settings (B.tables h) L v (fun o => A.ν.prob o) N g (A.maximum s S)) := by
  refine settings_of_activations (F := B.tables h) (s := L) (v := v)
    (fun o => A.ν.nonneg o o.property) P.opposite P.moving
    P.separate ?_ P.size P.groups P.count ?_
  swap
  · intro π left right he
    obtain ⟨e⟩ := P.placements π left right he
    exact ⟨B.activation h S v left right s e⟩
  · intro k o π
    change B.prob k * B.mass k o / A.θ o = (B.prob k / A.θ o) *
      Interleave.mass (A.V o).f (B.pre k) (cover D.A (L.atoms π k)) (cover D.A (v k))
    rw [P.measured k o o.property π, div_mul_eq_mul_div]

end Windows
end Frame
end
end SFM.LiveProgress
