module

public import SFM.FilterParameters
public import SFM.RelativeGainSupport

/-!
# Profitable slab experiment or safe initial exclusion

All alternative experiments start at the same positive history. We use
the ordinary posterior. Coverage requires only the positive support of
this posterior. The later monotonicity of the hidden flag and incumbent
then extends unanimity from the chosen forest to each full atom.
-/

@[expose] public section
namespace SFM.FilterTail
open Finset Movement Resample Budget InformationCost
open scoped Classical
noncomputable section

variable {Ω ι L U Y : Type*} [Fintype Ω] [Fintype ι] [Fintype L]
    {Z : U → Type*} [Fintype U] [∀ i, Fintype (Z i)]
    (μ : Law Ω) (X : L → Ω → Bool) (R : Records Ω U Z)
    (forest : ι → Finset (L × L)) (v : Ω → ι → ℝ) (B : Ω → ℝ)

/-- The one-time hidden exclusion at the first check without a
profitable test. Values B are the incumbent before testing any slab. -/
def firstLoss (a : Ω) := ∃ i ∈ univ, ∃ e ∈ forest i, v a i < B a ∧ X e.1 a ≠ X e.2 a

/-- A forest test has only a local price and an information guarantee.
The queried experiment used to read the improvement bit may depend on
the slab. -/
def drop (b n : ℝ) (trial : Ω → Y) :=
  energy X R b n μ.p - avg μ (fun a => energy X R b n (kernel μ trial a))

theorem spent_bound {b n : ℝ} (hb : 0 < b) (hn : 0 < n) (trial : Ω → Y) :
    avg μ (spent μ trial (RelativeGain.complete μ R)) ≤ drop μ X R b n trial := by
  rw [drop, ← mean_charge]
  apply avg_mono
  intro a _
  rw [RelativeGain.spent_eq]
  exact spent_le_charge μ trial X R hb hn a

variable {s : Scale} {n C N : ℕ}

theorem test_or_filter (F : Bounds s L n C N) {b : ℝ} (hb : 0 < b)
    (hM : (Fintype.card ι : ℝ) ≤ s.n)
    (hU : ∀ a, 0 < μ.p a → (below (v a) (B a)).card ≤ tailCap s)
    (hK : ∀ i, (forest i).card ≤ slabSize s)
    (hE : ∀ i e, e ∈ forest i →
      gap (fun _ => True) (X e.1) (X e.2) μ.p ≤ edgeCap s ∧
      RelativeGain.LocalCover μ R (fun _ => True) (X e.1) (X e.2) 2)
    (trial : ι → Ω → Y)
    (htrial : ∀ i a a', trial i a = trial i a' → (v a i < B a ↔ v a' i < B a')) :
    (∃ i, probeAllowance s < drop μ X R b s.n (trial i)) ∨
    2 * prob μ.p (firstLoss X forest v B) ≤ s.p 1 * s.p (-31488000) := by
  by_cases h : ∃ i, probeAllowance s < drop μ X R b s.n (trial i)
  · exact .inl h
  right
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (filter_budget F hM)
  have hk : 0 ≤ edgeCap s := mul_nonneg (by norm_num) (s.nn _)
  rw [← card_univ]
  apply Exclusion.initial_removal μ (RelativeGain.complete μ R) univ
    (fun i a => v a i < B a) forest (fun e => X e.1) (fun e => X e.2) trial
    (Nat.cast_nonneg _) hk
  · intro a ha
    have he := hU a ha
    simp only [flag, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast he
  · exact fun i _ => Nat.cast_le.mpr (hK i)
  · intro i _ e he
    obtain ⟨hgap, hc⟩ := hE i e he
    exact ⟨hgap, RelativeGain.covered _ _ _ _ _ hc⟩
  · exact fun i _ => htrial i
  · intro i _
    exact (spent_bound μ X R hb F.n_pos (trial i)).trans
      (le_of_not_gt fun hh => h ⟨i, hh⟩)

section Persistence

omit [Fintype Ω] [Fintype L] in
/-- If the incumbent can only improve and the flag can only decrease,
all tree edges of an improving slab remain unanimous on retained rows. -/
theorem edge_agrees {a : Ω} {G : Ω → Prop} {B' : Ω → ℝ}
    (hG : G a) (hs : G a → ¬firstLoss X forest v B a)
    (hb : B' a ≤ B a) {i : ι} (hi : v a i < B' a)
    {x y : L} (he : (x,y) ∈ forest i) : X x a = X y a := by
  by_contra hn
  exact hs hG ⟨i, mem_univ _, (x,y), he, hi.trans_le hb, hn⟩

omit [Fintype Ω] [Fintype L] in
theorem atom_agrees {a : Ω} {G : Ω → Prop} {B' : Ω → ℝ}
    (hG : G a) (hs : G a → ¬firstLoss X forest v B a)
    (hb : B' a ≤ B a) {i : ι} (hi : v a i < B' a)
    {x y : L} (hp : Relation.EqvGen (fun u w => (u,w) ∈ forest i) x y) :
    X x a = X y a := by
  induction hp with
  | rel u w hu => exact edge_agrees X forest v B hG hs hb hi hu
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [Fintype L] in
theorem edge_retained {G : Ω → Prop}
    (hz : 1 - prob μ.p G ≤ s.p (-31360000))
    {x y : L} (hd : gap (fun _ => True) (X x) (X y) μ.p ≤ edgeCap s) :
    gap G (X x) (X y) μ.p / prob μ.p G ≤ 2 * s.p (-31680000) := by
  have hn := s.small (show (-31360000:ℤ) < 0 by decide)
  have hg : 9 / 10 ≤ prob μ.p G := by linarith
  have hh : gap G (X x) (X y) μ.p ≤ gap (fun _ => True) (X x) (X y) μ.p := by
    rw [gap_eq, gap_eq]
    exact prob_mono μ.nonneg fun _ h => ⟨trivial, h.2⟩
  apply (div_le_iff₀ (by linarith : 0 < prob μ.p G)).mpr
  unfold edgeCap at hd
  linarith [mul_le_mul_of_nonneg_left hg (s.nn (-31680000)), s.nn (-31680000)]

end Persistence

end
end SFM.FilterTail
