module

public import SFM.PriceTransportOwner
public import SFM.LiveProgressScores

/-!
# Dyadic signature geometry for the absolute sampler

Use signed scores in [-2,2]. Our normalization is a translation
and dilation of the paper's common-shift construction. The root
is the dummy. Every other vertex chooses its representative by a
single public rank. Both the travel bounds and the telescoping
identity hold for every permitted phase.
-/

@[expose] public section
namespace SFM.PriceTransport.Mesh
open Finset Slab SlabSlack
open scoped Classical
noncomputable section

variable {ι A β : Type*}

/-- All assumptions on the public scores used to build the meshes. -/
structure Geometry (D : ι → ι → ℝ) (ρ : ι → ℝ) (s : A → ι → ℝ) (C L : ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ D i j
  radii : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 4
  short : ∀ i j, ρ i - ρ j ≤ D i j
  sep_nn : 0 ≤ C
  lip_nn : 0 ≤ L
  bound : ∀ a i, -2 ≤ s a i ∧ s a i ≤ 2
  separates : ∀ i j, ∃ a, D i j ≤ C * |s a i - s a j|
  lip : ∀ a i j, |s a i - s a j| ≤ L * D i j

def scale (n : ℕ) : ℝ := 4 / (2^n : ℕ)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
theorem twice (n : ℕ) : 2 * scale (n+1) = scale n := by
  unfold scale
  push_cast
  rw [pow_succ]
  ring

def normScore (u : ι → ℝ) := normalize 4 (3/2) u

theorem norm_bound {u : ι → ℝ} {i : ι} (h : -2 ≤ u i ∧ u i ≤ 2) :
    1 ≤ normScore u i ∧ normScore u i ≤ 2 := by
  simp only [normScore, normalize, Pi.smul_apply, smul_eq_mul]
  constructor <;> linarith [h.1,h.2]

theorem norm_diff (u : ι → ℝ) (i j : ι) :
    |normScore u i - normScore u j| = |u i - u j| / 4 := by
  simp only [normScore, normalize, Pi.smul_apply, smul_eq_mul, add_sub_add_right_eq_sub]
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (4:ℝ)⁻¹), inv_mul_eq_div]

def signature (s : A → ι → ℝ) (n : ℕ) (t : ℝ) (i : ι) (a : A) :=
  key (normScore (s a) i) t (2^n)

variable {D : ι → ι → ℝ} {ρ : ι → ℝ} {s : A → ι → ℝ} {C L : ℝ}
  (h : Geometry D ρ s C L) {t : ℝ} (ht : t ≤ 1)

include h ht in
theorem Geometry.nested (n : ℕ) (i j : ι)
    (he : signature s (n+1) t i = signature s (n+1) t j) :
    signature s n t i = signature s n t j := by
  funext a
  have hz := congrFun he a
  simp only [signature, pow_succ] at hz
  unfold signature
  rw [← Mesh.nested (norm_bound (h.bound a i)).1 ht,
    ← Mesh.nested (norm_bound (h.bound a j)).1 ht, hz]

include h ht in
theorem Geometry.diameter (n : ℕ) (i j : ι)
    (he : signature s n t i = signature s n t j) : D i j ≤ C * scale n := by
  obtain ⟨a,ha⟩ := h.separates i j
  have hx := small (K := 2^n) (norm_bound (h.bound a i)).1
    (norm_bound (h.bound a j)).1 ht (congrFun he a)
  rw [norm_diff] at hx
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ h.sep_nn)
  rw [scale, le_div_iff₀ (by positivity : (0 : ℝ) < (2^n : ℕ))]
  linarith

variable [Fintype ι] [LinearOrder β] (e : ι ↪ β)

def rep (e : ι ↪ β) (ρ : ι → ℝ) (s : A → ι → ℝ) (n : ℕ) (t : ℝ) :=
  owner e ρ (scale n) (signature s n t)

/-- Index zero is the root. Index n+1 is the level with mesh 4/2^n. -/
def stage (e : ι ↪ β) (ρ : ι → ℝ) (s : A → ι → ℝ) (t : ℝ) :
    ℕ → ι → Option ι
  | 0 => fun _ => none
  | n+1 => rep e ρ s n t

include h ht in
theorem Geometry.refines (n : ℕ) :
    Travel.Refines (stage e ρ s t n) (stage e ρ s t (n+1)) := by
  cases n with
  | zero =>
    intro i
    cases stage e ρ s t 1 i <;> rfl
  | succ n =>
    exact owner_nested e ρ _ _ (by linarith only [twice n, scale_pos n]) (h.nested ht n)

include h ht in
theorem Geometry.edge (n : ℕ) (i : ι) :
    Travel.cost D ρ (some i) (stage e ρ s t n i) ≤ (2*C+2)*scale n := by
  cases n with
  | zero =>
    rw [stage, Travel.cost]
    have he : scale 0 = 4 := by norm_num [scale]
    rw [he]
    linarith only [(h.radii i).2, h.sep_nn]
  | succ n =>
    refine (displacement e ρ _ _ (scale_pos n).le (h.diameter ht n) h.short i).trans_eq ?_
    rw [← twice n]
    ring

/-- At a sufficiently fine level, every class is a singleton and active. -/
structure Fine (D : ι → ι → ℝ) (ρ : ι → ℝ) (C : ℝ) (n : ℕ) : Prop where
  radii : ∀ i, scale n ≤ ρ i
  gap : ∀ i j, i ≠ j → C * scale n < D i j

variable {n : ℕ} (hf : Fine D ρ C n)
include h ht hf

theorem Geometry.end_rep (i : ι) : rep e ρ s n t i = some i := by
  refine terminal e ρ _ _ ?_ hf.radii i
  exact fun i j he => by_contra fun hne => (hf.gap i j hne).not_ge (h.diameter ht n i j he)

theorem Geometry.telescope [DecidableEq ι] (g : ι → ℝ) (x : Option ι) :
    (∑ k ∈ range (n+1),
      Travel.edge (stage e ρ s t k) (Travel.group (rep e ρ s k t) g) x) = balanced g x :=
  Travel.telescope (stage e ρ s t) (n+1) (fun _ => rfl) (h.end_rep ht e hf)
    (fun k _ => h.refines ht e k) g x

end
end SFM.PriceTransport.Mesh
