module

public import SFM.FiniteMenuPrimaryLottery

/-!
# Quality of the public trial lottery

For every physical table compatible with the observations, a single
public draw generates the independent trial list used in the primary
energy bound. This gives a failure probability bound on coded letters,
before charging the later calibrations.
-/

@[expose] public section
namespace SFM.FiniteMenu.Trial

open Finset Kernels SlabSlack BaseField Widths Folds
open scoped Classical
noncomputable section

variable {X : Type*} {K r d : ℕ} {P : Profile X} {V : X → ℝ} {B : ℝ}

/-- The score comparison and its calibration are downstream of this
event. A trial word has exactly the same support as under the original
importance-draw law, even though the weights are different. -/
structure Quality (D : PublicDraw (Fin r → X) K) (P : Profile X) (d : ℕ)
    (V : X → ℝ) (B : ℝ) : Prop where
  support : ∀ i, D.codes.decode i ∈ (trials P.draw r).support
  tail : ∑ i, D.codes.law.p i * P.failed d V B (D.codes.decode i) ≤ (1 / 2 : ℝ) ^ r

theorem quality_of_law (D : PublicDraw (Fin r → X) K) (hd : P.Covers d)
    (he : D.abstractLaw = trials (P.publicDraw hd) r)
    (hB : 0 < B) (hv : ∀ t ∈ P.μ.support, 0 ≤ V t) (havg : P.μ.mean V ≤ B) :
    Quality D P d V B := by
  constructor
  · intro i
    have h := D.codes.decode_mem i
    rw [congrArg SlabSlack.Law.support he] at h
    exact h
  · rw [D.codes.mean (P.failed d V B), he]
    exact P.public_amplified hd hB hv havg r

theorem good_of_success {t : Fin r → X} (hf : P.failed d V B t = 0) :
    ∃ j, P.good d V B (t j) := by
  by_contra hn
  simp only [Profile.failed, ite_eq_right hn, one_ne_zero] at hf

variable {α Z : Type} [Fintype α] [DecidableEq α] [Fintype Z]
    {f : Finset α → ℝ} {q g : α → ℝ} {R S : Finset ℝ}
    {a δ l t u J : ℝ} {m n : ℕ}

theorem primary_quality (hf : IsSubmodular f) (he : f ∅ = 0) (hg : IsBase f g)
    (hq : lovasz f q = ∑ i, q i * g i)
    (k : ℕ) (v φ : ℕ → α → ℝ)
    (hc : ∀ j ≤ k, Recenter (v j) (φ j)) (hn : ∀ j < k, v (j+1) = magnitude (φ j))
    (hgrid : Grid R q (φ k)) (hm : Mesh R a δ n)
    (ha : a ∈ R) (hb : tick a δ n ∈ R) (hab : a < tick a δ n)
    (hm' : 0 < m) (hp : 0 < sweep R a (tick a δ n) (profile f q (φ k)))
    (z : Z → α → ℝ) (hgri : ∀ i, Grid S q (z i))
    (hu : ∀ y ∈ S, l < y → y ≤ t → levelGap S y = u / m)
    (phase : Z → ℝ → Fin m)
    (hJ : centeredWidth f q (v 0) ≤ J) (hZ : (∑ i, centeredWidth f q (z i)) ≤ J)
    (hu0 : 0 ≤ u) (hd : 2 * n ≤ 2 ^ d) (D : PublicDraw (Fin r → ℝ × Fin m) K)
    (hD : D.abstractLaw = trials ((primary hf q (φ k) ha hb hab hm' hp).publicDraw
      (primary_covers hf q (φ k) ha hb hab hm' hp (Repair.mesh_covers hm hd))) r) :
    Quality D (primary hf q (φ k) ha hb hab hm' hp) d
      (energyCost f g q (φ k) z S l t u J (tick a δ n - a) phase) (4 * J) := by
  obtain ⟨hj, _, havg⟩ :=
    comparison_energy hf he hg hq k v φ hc hn hgrid ha hb hab hm' hp z hgri hu phase hJ hZ
  apply quality_of_law D _ hD (by positivity) _ havg
  exact fun x _ => energy_nonneg hf hg hj.le hu0 (sub_nonneg.mpr hab.le) (φ k) z phase x

end
end SFM.FiniteMenu.Trial
