module
public import SFM.SparseList
public import SFM.CenterUpdateBase
import Mathlib.Tactic.Positivity

/-!
# The entire list separates the reset metric

The finite maximum includes the base as an extra index. The lists
for different supports may depend on different birth corrections and
stopping spans. One common slope gives a uniform distortion.
-/

@[expose] public section
namespace SFM.Sparse
open Finset Budget BaseField EpochCounts Layers CenterUpdate
noncomputable section

variable {χ ι γ Z : Type*} [Fintype χ] {G : Geometry χ γ}
  {s : Scale} {p : χ → ℝ} {lift : ι ↪ χ} {w : ι → ℝ}
  {n : ℕ} {a ζ : ℝ} {ε b : γ → ℝ} {d : γ → ℕ} {v : γ → Data χ n}

def pull (G : Geometry χ γ) (lift : ι ↪ χ) := fun i j => G.raw (lift i) (lift j)

/-- Conditions on the frozen base restricted to the live quotient. -/
structure Reset (s : Scale) (G : Geometry χ γ) (p : χ → ℝ) (lift : ι ↪ χ)
    (w : ι → ℝ) : Prop where
  coeff : ∀ i, 0 ≤ w i
  raw_le : ∀ i j, G.raw (lift i) (lift j) ≤ 1
  distinct : ∀ i j, i ≠ j → s.p (-32000064) ≤ G.raw (lift i) (lift j)
  base : ∀ i j, edge G.base p (lift i) (lift j) = basal s w (p ∘ lift) (pull G lift) i j

omit [Fintype χ] in
theorem Reset.of_offset {c : χ → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hraw : ∀ i j, G.raw i j ≤ 1)
    (hd : ∀ i j, i ≠ j → s.p (-32000064) ≤ G.raw (lift i) (lift j))
    (hb : G.base = CenterUpdate.offset s c G.raw) : Reset s G p lift (c ∘ lift) :=
  ⟨fun _ => hc _, fun _ _ => hraw _ _, hd, fun i j => by
    rw [hb]
    exact offset_eq s c G.raw p _ _⟩

omit [Fintype χ] in
theorem Reset.live (h : Reset s G p lift w) (u : γ) :
    Live s lift (p ∘ lift) w (pull G lift) (edge (G.scaled u) p) (G.factor u) :=
  ⟨h.coeff, fun _ _ => G.raw_pseudo.nonneg _ _, h.raw_le, h.distinct, fun _ _ => le_rfl⟩

abbrev Combined (Z γ : Type*) (n m : ℕ) := Z ⊕ (γ × FieldIndex n m)

def combined (G : Geometry χ γ) (lift : ι ↪ χ) (z : Z → ι → ℝ)
    (a : ℝ) (ε : γ → ℝ) (ζ : ℝ) (d : γ → ℕ) (v : γ → Data χ n) :
    Combined Z γ n (Fintype.card χ) → ι → ℝ
  | .inl j => z j
  | .inr (u,t) => entry (G.factor u) a (ε u) ζ (d u) (v u) t ∘ lift

theorem distortion_ge (m : ℕ) (ha : 0 < a) (ha' : a ≤ 1) :
    8 ≤ distortion m a := by
  have h1 : (1 : ℝ) ≤ levels m := by exact_mod_cast (show 1 ≤ levels m from levels_pos _)
  rw [distortion, le_div_iff₀ ha]
  linarith only [h1,ha']

variable [Fintype γ] {z : Z → ι → ℝ}
  (h : Reset s G p lift w)
  (H : ∀ u, Series s (G.outside u) (G.available u) (edge (G.scaled u) p)
    (G.factor u) a (ε u) ζ (b u) (d u) (v u))

include H h

/-- Neither the number of supports nor their overlap affects the
separation factor. The empty support family is permitted. -/
theorem separates (ha : 0 < a) (ha' : a ≤ 1)
    (hz : ∀ i j, ∃ k, edge G.base p (lift i) (lift j) ≤ 4 * |z k i-z k j|) (i j : ι) :
    ∃ t : Combined Z γ n (Fintype.card χ),
      G.metric p (lift i) (lift j) ≤ distortion (Fintype.card χ) a *
        |combined G lift z a ε ζ d v t i - combined G lift z a ε ζ d v t j| := by
  by_cases hb : G.metric p (lift i) (lift j) ≤ 2 * edge G.base p (lift i) (lift j)
  · obtain ⟨k, hk⟩ := hz i j
    refine ⟨.inl k, ?_⟩
    change _ ≤ distortion (Fintype.card χ) a * |z k i - z k j|
    exact (show G.metric p (lift i) (lift j) ≤ 8 * |z k i - z k j|
      by linarith only [hb,hk]).trans
        (mul_le_mul_of_nonneg_right (distortion_ge _ ha ha') (abs_nonneg _))
  have hbase := (edge_pseudo G.base_pseudo p).nonneg (lift i) (lift j)
  have hij : i ≠ j := by
    rintro rfl
    rw [(G.pseudo p).self] at hb
    exact hb (by linarith only [hbase])
  obtain ⟨u, _, hu⟩ := exists_mem_eq_sup' univ_nonempty (G.piece p (lift i) (lift j))
  change G.metric p (lift i) (lift j) = _ at hu
  cases u with
  | none =>
    change G.metric p (lift i) (lift j) = edge G.base p (lift i) (lift j) at hu
    exact False.elim (hb (by linarith only [hu,hbase]))
  | some u =>
    rw [← contract_piece] at hu
    rw [h.base, hu] at hb
    obtain ⟨t, _, ht⟩ :=
      (H u).witness (h.live u) (G.factor_nonneg u) i j hij (le_of_not_ge hb)
    exact ⟨.inr (u,t),hu.le.trans ht⟩

omit h in
theorem combined_lip {A : ℝ} (hA : 2*a ≤ A) (ha : 0 ≤ a) (hzeta : 0 ≤ ζ)
    (hz : ∀ k i j, |z k i-z k j| ≤ A * edge G.base p (lift i) (lift j))
    (t : Combined Z γ n (Fintype.card χ)) (i j : ι) :
    |combined G lift z a ε ζ d v t i - combined G lift z a ε ζ d v t j| ≤
      A * G.metric p (lift i) (lift j) + ζ := by
  have hA' := (mul_nonneg zero_le_two ha).trans hA
  cases t with
  | inl t =>
    exact (hz t i j).trans ((mul_le_mul_of_nonneg_left (G.base_le p _ _) hA').trans
      (le_add_of_nonneg_right hzeta))
  | inr t =>
    obtain ⟨u,t⟩ := t
    refine ((H u).lip (edge_pseudo (G.scaled_pseudo u) p) t (lift i) (lift j)).trans
      (add_le_add ?_ le_rfl)
    rw [contract_piece]
    exact mul_le_mul hA (G.piece_le p _ _ _) ((G.piece_pseudo p _).nonneg _ _) hA'

theorem combined_exact_lip {A : ℝ} (hA : 2*a ≤ A) (ha : 0 ≤ a) (hzeta : Tick s ζ)
    (hz : ∀ k i j, |z k i-z k j| ≤ A * edge G.base p (lift i) (lift j))
    (t : Combined Z γ n (Fintype.card χ)) (i j : ι) :
    |combined G lift z a ε ζ d v t i - combined G lift z a ε ζ d v t j| ≤
      (A+1) * G.metric p (lift i) (lift j) := by
  by_cases hij : i = j
  · subst j
    rw [sub_self, abs_zero, (G.pseudo p).self, mul_zero]
  have hd := (discount_floor s (h.distinct i j hij)).trans
    (metric_lower (t := p (lift i) - p (lift j)) s (h.coeff i) (h.coeff j)
      (G.raw_pseudo.nonneg _ _) (h.raw_le i j)).1
  have hd' : s.p (-32000320) ≤ G.metric p (lift i) (lift j) :=
    hd.trans ((h.base i j).symm.le.trans (G.base_le p _ _))
  rw [add_mul, one_mul]
  refine (combined_lip H hA ha hzeta.pos.le hz t i j).trans (add_le_add le_rfl ?_)
  linarith only [hd', hzeta.upper, s.step_le (show (-32000384:ℤ) < -32000320 by decide),
    s.nn (-32000384)]

end
end SFM.Sparse
