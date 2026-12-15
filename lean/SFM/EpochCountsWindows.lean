module
public import SFM.EpochCountsBundles
public import SFM.CenterUpdateGeometry
public import SFM.InformationCostScales

/-!
# Bundles preserve distance through the exterior

The deterministic family of partition counters is fixed before any
support grows. Every positive full shortcut admits a dyadic scale and
a bundle at that scale, giving the comparison in the ordinary age
estimate at the current visit.
-/

@[expose] public section
namespace SFM.EpochCounts
open Finset Layers CenterUpdate
open scoped Classical
noncomputable section

variable {α ι : Type*} [Fintype α] {n : ℕ} {D : α → α → ℝ}

abbrev Pass (α : Type*) [Fintype α] := Fin (height α)
abbrev ScaleIndex (n : ℕ) := InformationCost.Levels n
def width (k : ScaleIndex n) := 2 * InformationCost.unit k

theorem width_pos (k : ScaleIndex n) : 0 < width k :=
  mul_pos (by norm_num) (InformationCost.unit_pos k)

theorem window (hn : 2 ≤ n) {z : ℝ} (hl : 8 / (n : ℝ)^3 ≤ z) (hu : z ≤ 16) :
    ∃ k : ScaleIndex n, z / 4 ≤ width k ∧ width k ≤ z / 2 := by
  have h : 1 / (n : ℝ)^3 ≤ z / 8 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8), div_mul_eq_mul_div, one_mul]
    exact hl
  obtain ⟨k, hk, hk'⟩ := InformationCost.round_up hn h (by linarith)
  exact ⟨k, by unfold width; linarith, by unfold width; linarith⟩

structure Deck (n : ℕ) (D : α → α → ℝ) where
  owner : ScaleIndex n → Pass α → α → α
  small : ∀ g k i j, owner g k i = owner g k j → D i j ≤ width g / 2
  padded : ∀ g i, ∃ k, ∀ j, D i j ≤ width g / (8 * height α) → owner g k i = owner g k j

theorem deck (hd : IsPseudometric D) : Nonempty (Deck n D) := by
  have h (g : ScaleIndex n) := Padding.padded hd (width_pos g)
  choose f hf using h
  exact ⟨⟨f, fun g => (hf g).1, fun g => (hf g).2⟩⟩

namespace Deck
variable (P : Deck n D) {S : ℕ → Finset α} (hs : Monotone S)

def counter (g : ScaleIndex n) (k : Pass α) : Counter α := ⟨S, hs, P.owner g k⟩

theorem deep_cell (t : ℕ) (i : α) {z : ℝ} (hz : 0 < z)
    (g : ScaleIndex n) (hl : z / 4 ≤ width g) (hu : width g ≤ z / 2)
    (hdepth : ∀ x, x ∉ S t → z/2 ≤ D i x) :
    ∃ k j, ∀ x, x ∉ (P.counter hs g k).bundle t j → z / (32 * height α) ≤ D i x := by
  obtain ⟨k, hk⟩ := P.padded g i
  have h (x : α) (he : (P.counter hs g k).owner x = (P.counter hs g k).owner i) :
      x ∈ S t := by
    by_contra hn
    linarith only [hz, hu, hdepth x hn, P.small g k i x he.symm]
  obtain ⟨j, hj⟩ := (P.counter hs g k).locate h
  refine ⟨k,j, fun x hx => ?_⟩
  have hstrict : width g / (8 * height α) < D i x :=
    lt_of_not_ge (fun he => hx (hj x (hk x he).symm))
  have hp : 0 < (height α : ℝ) := Nat.cast_pos.mpr (height_pos α)
  refine le_trans ?_ hstrict.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hl hp.le]

variable [Fintype ι]

/-- Every nonempty bundle is present at the same direct distances.
Empty bundles require no position in the stored geometry. -/
def Ready (G : Geometry α ι) (x : α → ℝ) (t : ℕ) : Prop :=
  ∀ g k j, ((P.counter hs g k).bundle t j).Nonempty →
    ∃ l, edge (G.scaled l) x = D ∧
      ∀ v ∈ G.outside l, v ∉ (P.counter hs g k).bundle t j

theorem from_deep (G : Geometry α ι) (x : α → ℝ) (t : ℕ)
    (hr : P.Ready hs G x t) (hn : 2 ≤ n) (hd : IsPseudometric D)
    {z : ℝ} (hz : 0 < z) (hl : 8 / (n : ℝ)^3 ≤ z) (hu : z ≤ 16)
    (i j : α) (hij : z ≤ D i j)
    (hdepth : ∀ y, y ∉ S t → z / 2 ≤ D i y) :
    z ≤ 32 * height α * G.metric x i j := by
  obtain ⟨g,hg,hg'⟩ := window hn hl hu
  obtain ⟨k,m,hm⟩ := P.deep_cell hs t i hz g hg hg' hdepth
  have hp : 0 < (height α : ℝ) := Nat.cast_pos.mpr (height_pos α)
  have hp' : 1 ≤ (height α : ℝ) := by exact_mod_cast height_pos α
  have hi : i ∈ (P.counter hs g k).bundle t m := by
    by_contra h
    have hh := hm i h
    rw [hd.self] at hh
    exact (show 0 < z / (32 * height α) by positivity).not_ge hh
  obtain ⟨l,he,ho⟩ := hr g k m ⟨i,hi⟩
  rw [← div_le_iff₀' (by positivity : 0 < 32 * (height α : ℝ))]
  apply le_trans _ (G.piece_le x i j (some l))
  rw [Geometry.piece, shortcut, he]
  refine le_min ((div_le_self hz.le (by linarith)).trans hij) ?_
  refine (le_add_of_nonneg_right (G.depth_nonneg x l j)).trans' ?_
  unfold Geometry.depth
  rw [he]
  exact le_inf' _ _ fun y hy => hm y (ho y hy)

theorem comparison (G : Geometry α ι) (x : α → ℝ) (t : ℕ)
    (hr : P.Ready hs G x t) (hn : 2 ≤ n) (hd : IsPseudometric D)
    (h : α → ℝ) (hle : ∀ i v, v ∉ S t → h i ≤ D i v)
    (i j : α) (hl : 0 < shortcut D h i j → 8 / (n : ℝ)^3 ≤ shortcut D h i j)
    (hu : D i j ≤ 16) :
    shortcut D h i j ≤ 32 * height α * G.metric x i j := by
  let z := shortcut D h i j
  have h₁ : z ≤ D i j := min_le_left _ _
  have h₂ : z ≤ h i + h j := min_le_right _ _
  rcases le_or_gt z 0 with hneg | hpos
  · exact hneg.trans (mul_nonneg (by positivity) ((G.pseudo x).nonneg _ _))
  rcases le_total (h j) (h i) with hij | hji
  · exact P.from_deep hs G x t hr hn hd hpos (hl hpos) (h₁.trans hu) i j h₁
      (fun y hy => by linarith only [h₂,hij,hle i y hy])
  · rw [(G.pseudo x).symm i j]
    exact P.from_deep hs G x t hr hn hd hpos (hl hpos) (h₁.trans hu) j i
      (h₁.trans_eq (hd.symm i j)) (fun y hy => by linarith only [h₂,hji,hle j y hy])

end Deck
end
end SFM.EpochCounts
