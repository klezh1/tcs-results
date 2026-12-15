module

public import SFM.LiveProgressBoostScores
public import SFM.PriceTransportScores

/-!
# The measured cost and the mesh for the one-support sampler

The same dummy radius is used in both the measured and full costs.
The separation floor of the base suffices for the measured cost. The
mesh ends after the ceiling of twice the binary logarithm of the
physical ground size.
-/

@[expose] public section
namespace SFM.LiveProgress.Boost
open Finset CenterUpdate PriceTransport
noncomputable section

variable {ι χ J I : Type*} {s : Budget.Scale}
  {G : Geometry χ J} {p : χ → ℝ} {lift : ι ↪ χ} {c : ι → ℝ}
  {D : ι → ι → ℝ} {q : ι → ℝ} {C L : ℝ} {x : I → ι → ℝ}

def radii (q : ι → ℝ) (i : ι) := radius (q i)

structure Floor (s : Budget.Scale) (D : ι → ι → ℝ) (q : ι → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ D i j
  radius : ∀ i, s.p (-32000320) ≤ radii q i
  distinct : ∀ i j, i ≠ j → s.p (-32000320) ≤ D i j
  center : ∀ i j, |q i - q j| ≤ 16 * D i j

theorem floor (h : Sparse.Reset s G p lift c) (hr : ∀ i, s.p (-32000320) ≤ radii (p ∘ lift) i)
    (hd : ∀ i j, edge G.base p (lift i) (lift j) ≤ D i j) :
    Floor s D (p ∘ lift) := by
  refine ⟨fun i j => ((edge_pseudo G.base_pseudo p).nonneg _ _).trans (hd i j), hr, ?_, ?_⟩
  · intro i j hij
    exact (base_bound h i j hij).trans ((le_add_of_nonneg_right
      (div_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 16))).trans (hd i j))
  · intro i j
    have he := hd i j
    simp only [edge, Function.comp_apply] at he ⊢
    linarith only [he, G.base_pseudo.nonneg (lift i) (lift j)]

theorem mesh_size {n : ℕ} (hn : s.n = n) :
    Mesh.scale (Nat.clog 2 (n ^ 2)) ≤ s.p (-63999999) := by
  have hlim : s.p 64000000 ≤ ((2 ^ Nat.clog 2 (n ^ 2) : ℕ) : ℝ) := by
    rw [show s.p 64000000 = s.n ^ 2 by rw [sq, ← s.unit, s.mul]; rfl, hn]
    exact_mod_cast Nat.le_pow_clog (show 1 < 2 by decide) (n ^ 2)
  rw [Mesh.scale, div_le_iff₀ ((s.positive _).trans_le hlim)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hlim (s.nn _))
  rw [s.mul]
  have h := s.step_le (show (0 : ℤ) < -63999999 + 64000000 by decide)
  rw [s.pzero] at h
  linarith only [h]

namespace Floor
variable (h : Floor s D q)
include h

theorem range (i : ι) : 0 ≤ radii q i ∧ radii q i ≤ 4 := by
  refine ⟨(s.nn _).trans (h.radius i), ?_⟩
  unfold radii CenterUpdate.radius
  linarith only [min_le_left (q i) (1 - q i), min_le_right (q i) (1 - q i)]

theorem geometry (e : Scores x D C L) (hc : 0 ≤ C) (hl : 0 ≤ L) :
    Mesh.Geometry D (radii q) x C L := by
  refine ⟨h.nn, h.range, ?_, hc, hl, e.range, e.separates, e.lip⟩
  intro i j
  have he := (le_abs_self _).trans (radius_lip (q i) (q j))
  exact he.trans ((div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
    (by linarith only [h.center i j]))

theorem fine {n : ℕ} (hn : s.n = n) (hc : C ≤ 2 * s.p 1) :
    Mesh.Fine D (radii q) C (Nat.clog 2 (n ^ 2)) := by
  refine ⟨fun i => (mesh_size hn).trans ((s.mono (by decide)).trans (h.radius i)), ?_⟩
  intro i j hij
  have hu := mul_le_mul hc (mesh_size hn) (Mesh.scale_pos _).le
    (mul_nonneg zero_le_two (s.nn _))
  rw [mul_assoc, s.mul] at hu
  apply lt_of_lt_of_le _ (h.distinct i j hij)
  linarith only [hu, s.step_le (show (1 : ℤ) + -63999999 < -32000320 by decide),
    s.positive (1 + -63999999)]

theorem separated (i j : Option ι) (hij : i ≠ j) :
    s.p (-32000320) ≤ Travel.cost D (radii q) i j := by
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact h.radius _
  · exact h.radius _
  · exact le_min (h.distinct _ _ (mt (congrArg some) hij))
      ((h.radius _).trans (le_add_of_nonneg_right (h.range _).1))

omit h in
def scale (h : Floor s D q) : Slab.Scale ι where
  w := s.p (-31999680)
  g₀ := s.p (-32000704)
  κ := s.p (-1025)
  δ := s.p (-32000321)
  w_pos := s.positive _
  g₀_pos := s.positive _
  κ_pos := s.positive _
  δ_pos := s.positive _
  cost := Travel.cost D (radii q)
  nonneg := Travel.cost_nonneg h.nn fun i => (h.range i).1
  separated i j hij := by
    linarith only [h.separated i j hij, s.nn (-32000321),
      s.step_le (show (-32000321 : ℤ) < -32000320 by decide)]

theorem cost_le {D' : ι → ι → ℝ} (hm : ∀ i j, D i j ≤ D' i j) (i j : Option ι) :
    h.scale.cost i j ≤ Travel.cost D' (radii q) i j := by
  cases i <;> cases j
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact min_le_min (hm _ _) le_rfl

end Floor
end
end SFM.LiveProgress.Boost
