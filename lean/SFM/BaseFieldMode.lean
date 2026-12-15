module

public import SFM.BaseFieldContact
public import SFM.BaseFieldPressure
public import SFM.RestrictionAuditAnchors
import Mathlib.Tactic.Positivity

/-!
# Geometric input to the two primary probes

Anchors are representatives in the actual lists. The supported pairs
of a recorded probe therefore inherit separation and the internal
tree hypotheses. A radius-uniform matching estimate suffices at every
dyadic enlargement. In the other regime the injective tile anchors
need only belong to a sparse set for their own window.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Budget PressureAssembly Centering Posterior RestrictionAudit
noncomputable section

variable {Ω Y α ι W γ β : Type*}
    [Fintype Y] [DecidableEq α] [Fintype W]
    [Fintype γ] [DecidableEq γ] [Fintype β] [DecidableEq β] [DecidableEq ι]
    {F : Tables Ω α ι W} {A : Side α ι W γ} {B : Side α ι W β}
    {N : ℕ} {G Λ : ℝ} {rep : ι → α} {d : α → α → ℝ}
    {V : Finset α} {t δ η C P r : ℝ}

theorem unanimous_tree {x : α} (hx : x ∈ V) (hd : ∀ i ∈ V, d x i = 0)
    (hη : 0 ≤ η) : Probe.TreeBound V x d η := by
  classical
  refine ⟨hx, V.image (fun i => (x, i)), ?_, ?_⟩
  · intro T hT ht hne
    by_cases h : x ∈ T
    · obtain ⟨i, hi, hi'⟩ := not_subset.mp (show ¬V ⊆ T from fun hh => hne (Subset.antisymm hT hh))
      exact ⟨(x,i), mem_image.mpr ⟨i,hi,rfl⟩, Or.inl ⟨h, mem_sdiff.mpr ⟨hi, hi'⟩⟩⟩
    · obtain ⟨i, hi⟩ := ht
      exact ⟨(x,i), mem_image.mpr ⟨i, hT hi, rfl⟩, Or.inr ⟨hi, mem_sdiff.mpr ⟨hx,h⟩⟩⟩
  · apply le_trans _ hη
    apply le_of_eq
    refine sum_eq_zero fun e he => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    exact hd i hi

/-- It suffices to control distances within actual tiles of a side. -/
def TileDiameter (A : Side α ι W γ) (rep : ι → α) (d : α → α → ℝ) (δ : ℝ) : Prop :=
  ∀ i j, ∀ x ∈ A.tilesOf i j, ∀ y ∈ A.tilesOf i j, d (rep x) (rep y) ≤ δ

omit [DecidableEq α] [Fintype γ] [DecidableEq γ] [DecidableEq ι] in
theorem tile_close (ha : Anchored A rep) (ht : TileDiameter A rep d δ)
    {x : ι} {k : W} {u : A.Draw} (hx : x ∈ A.atoms u k) : d (rep x) (A.point x) ≤ δ := by
  obtain ⟨w, hw, hxw⟩ := List.mem_flatten.mp hx
  rw [A.consistent k u w hw x hxw]
  unfold Side.order PermutationClock.schedule at hw
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hw
  obtain ⟨j, he⟩ := List.mem_ofFn.mp hi
  subst w
  obtain ⟨y, hy, he⟩ := ha i (u i j)
  rw [he]
  exact ht _ _ x hxw y hy

/-- A matching at distance u is charged directly to u. The assumption
does not refer to a particular probe, tape or channel posterior. -/
def Crossings (b : Scale) (F : Tables Ω α ι W) (V : Finset α)
    (d : α → α → ℝ) (t C : ℝ) : Prop :=
  ∀ u, t ≤ u → ∀ o k, HasMatching
    (fun x z => d x z ≤ u ∧ bit (F.X o) x ≠ bit (F.X o) z) V k → (k : ℝ) ≤ C * b.n * u

def TreeOn (F : Tables Ω α ι W) (A : Side α ι W γ) (rep : ι → α)
    (d : α → α → ℝ) (η : ℝ) : Prop :=
  ∀ k u, ∀ i ∈ A.atoms u k, Probe.TreeBound (F.atom i) (rep i) d η

/-- Finite sets of representatives witnessing the density condition.
No comparison across different windows is needed. -/
def SparseAnchors (b : Scale) (A : Side α ι W γ) :=
  ∀ i, ∃ U : Finset α, U.card ≤ ⌈b.p 31680000⌉₊ ∧
    ∀ j, A.anchor (A.tilesOf i j) ∈ U

omit [DecidableEq α] [Fintype γ] [DecidableEq γ] [DecidableEq ι] in
theorem sparse_anchor_size {b : Scale} (hs : SparseAnchors b A) (i : γ) :
    ((A.size i + 1 : ℕ) : ℝ) ≤ thin b ^ 2 := by
  classical
  obtain ⟨U, hu, hu'⟩ := hs i
  have h := Fintype.card_le_of_injective
    (fun j => (⟨A.anchor (A.tilesOf i j), hu' j⟩ : ↥U))
    (fun _ _ he => A.injective i (congrArg Subtype.val he))
  rw [Fintype.card_fin, Fintype.card_coe] at h
  exact thin_size b (by omega)

variable (b : Scale) {ν : SlabSlack.Law Ω} {F : Tables (↥ν.support) α ι W}
  (E : Probe F A B Y N G Λ)

theorem single_mode (hsize : SparseAnchors b A) (hl : Anchored A rep)
    (hd : TileDiameter A rep d δ) (ho : Opposite A B rep d t)
    (ht : TreeOn F A rep d η) (ht' : TreeOn F B rep d η)
    (hsmall : 8 * (2 / (N : ℝ) ^ 89 + 2 * (4 * η + 2 * δ)) ≤ t) :
    Mode E rep d (thin b) t δ η := by
  refine .single (sparse_anchor_size hsize) ?_ ?_ ?_ hsmall
  · intro y hy
    obtain ⟨u, v, hi, hj⟩ := live_opposite E hy
    exact Or.inl ⟨ht _ u _ hi, ht' _ v _ hj⟩
  · intro y hy
    obtain ⟨u, v, hi, hj⟩ := live_opposite E hy
    exact ho _ u v _ hi _ hj
  · intro y hy
    obtain ⟨u, _, hi, _⟩ := live_opposite E hy
    exact tile_close (u := u) hl hd hi

theorem both_mode (hV : Anchor.Geometry V d) (hrep : ∀ i, rep i ∈ V)
    (hl : Anchored A rep) (hr : Anchored B rep)
    (hd : TileDiameter A rep d δ) (hd' : TileDiameter B rep d δ) (ho : Opposite A B rep d t)
    (ht : TreeOn F A rep d η) (ht' : TreeOn F B rep d η)
    (hu : ∀ x y, d x y ≤ 1) (hs : 0 < t)
    (hsmall : 32 * (2 / (N : ℝ) ^ 89 + 2 * (8 * η + 4 * δ)) ≤ t)
    (hm : Crossings b F V d t C) (hP : 1 ≤ P) (hp : 16 * C * r ≤ P ^ 2)
    (hR : 4 * ((Nat.clog 2 V.card : ℝ) + 1) ≤ r) :
    Mode E rep d (wide b P t) t δ η := by
  obtain ⟨n, _, hc⟩ := anchor_cover E hl hr ho hu hs
  refine .both V n r ?_ hc hR ?_ hsmall
  · refine ⟨hV, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      obtain ⟨x, _, he⟩ := hl i j
      exact he.symm ▸ hrep x
    · intro i j
      obtain ⟨x, _, he⟩ := hr i j
      exact he.symm ▸ hrep x
    · intro y hy
      obtain ⟨u, _, hi, _⟩ := live_opposite E hy
      obtain ⟨x, _, he⟩ := anchor_in_list hl hi
      exact he.symm ▸ hrep x
    · intro y hy
      obtain ⟨_, v, _, hj⟩ := live_opposite E hy
      obtain ⟨x, _, he⟩ := anchor_in_list hr hj
      exact he.symm ▸ hrep x
    · intro y hy
      obtain ⟨u, _, hi, _⟩ := live_opposite E hy
      exact ht _ u _ hi
    · intro y hy
      obtain ⟨_, v, _, hj⟩ := live_opposite E hy
      exact ht' _ v _ hj
    · intro y hy
      obtain ⟨u, _, hi, _⟩ := live_opposite E hy
      exact tile_close (u := u) hl hd hi
    · intro y hy
      obtain ⟨_, v, _, hj⟩ := live_opposite E hy
      exact tile_close (u := v) hr hd' hj
  · intro j _ o k hk
    have hr' : 1 ≤ r := by
      have : 0 ≤ (Nat.clog 2 V.card : ℝ) := by positivity
      linarith
    have h₁ : t ≤ t * 2 ^ j := le_mul_of_one_le_right hs.le (one_le_pow₀ one_le_two)
    have h₂ : t ≤ t * 2 ^ j * r := h₁.trans
      (le_mul_of_one_le_right (hs.le.trans h₁) hr')
    have h₃ := h₂.trans (le_mul_of_one_le_left (hs.le.trans h₂) (show (1:ℝ) ≤ 4 by norm_num))
    exact (hm _ h₃ o k hk).trans (wide_matching b hs.le (zero_le_one.trans hP) hp j)

end
end SFM.BaseField
