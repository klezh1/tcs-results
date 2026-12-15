module

public import SFM.LiveProgressStrips
public import SFM.SparseOrientation

/-!
# Sparse windows from the common survey decisions

The list and the strip plans depend only on the geometry. Each paid
decision selects a single strip for its whole retained fiber. Its
public activation probability and the actual four-corner mass supply
both inequalities in the profile.
-/

@[expose] public section
namespace SFM.LiveProgress.Strips
open Finset Slab CenterUpdate Sparse Sparse.Parity
noncomputable section

variable {χ γ Z : Type} [Fintype χ] [Fintype γ] [Fintype Z] [Nonempty Z] [DecidableEq Z]
  [DecidableEq χ] {α ι σ β Ω : Type*} [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α]
  [DecidableEq ι] [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}
  {s : Budget.Scale} {G : Geometry χ γ} {p : χ → ℝ}
  {lift : ι ↪ χ} {c : ι → ℝ} {n : ℕ} {a ζ : ℝ}
  {ε b : γ → ℝ} {d : γ → ℕ} {v : γ → Sparse.Data χ n} {z : Z → ι → ℝ}

abbrev kinds (G : Geometry χ γ) (a ζ : ℝ) (d : γ → ℕ) (k : Entries χ γ n) :=
  Families (count a (BaseField.span ζ (d k.1)) (G.factor k.1) k.2.1)

def height (G : Geometry χ γ) (a ζ : ℝ) (d : γ → ℕ) (k : Entries χ γ n)
    (i : kinds G a ζ d k) := period ζ (d k.1 + k.2.1) i.1

abbrev Plans (G : Geometry χ γ) (lift : ι ↪ χ) (q : ι → ℝ) (a : ℝ) (ε : γ → ℝ)
    (ζ : ℝ) (d : γ → ℕ) (v : γ → Sparse.Data χ n) :=
  ∀ k : Entries χ γ n, Plan q (angles a (ε k.1) ζ (d k.1) (v k.1) k.2 lift)
    (count a (BaseField.span ζ (d k.1)) (G.factor k.1) k.2.1) (n^2)
    (quarter (d k.1 + k.2.1)) (period ζ (d k.1 + k.2.1)) ζ
    (activeSet (G.outside k.1) lift) (tolerance n) (precision n)

omit [Fintype γ] [DecidableEq ι] in
theorem plans {q : ι → ℝ}
    (hs : ∀ u, Series s (G.outside u) (G.available u) (edge (G.scaled u) p)
      (G.factor u) a (ε u) ζ (b u) (d u) (v u))
    (hq : ∀ i, (0 ≤ q i ∧ q i ≤ 1) ∧ Repair.aligned 0 ζ (q i)) :
    Nonempty (Plans G lift q a ε ζ d v) :=
  ⟨fun k => Classical.choice ((hs k.1).plan hq k.2)⟩

variable (A : Frame D r t Ω) (P : Plans G lift D.q a ε ζ d v)

abbrev Decisions :=
  ∀ k, (P k).Decision A.ν.support (oracle A)

omit [Fintype γ] in
theorem decisions
    (hread : ∀ k, ∀ x ∈ A.ν.support, ∀ y ∈ A.ν.support, ∀ i : kinds G a ζ d k,
      ∀ u ∈ occupied (activeSet (G.outside k.1) lift) D.q (height G a ζ d k i) (n^2) i.2,
      ∀ j, (P k).Same i u (oracle A x) (oracle A y) j) :
    Nonempty (Decisions A P) := by
  have hv : A.ν.support.Nonempty := by
    by_contra hem
    have hm := A.ν.mass
    rw [not_nonempty_iff_eq_empty.mp hem, sum_empty] at hm
    exact zero_ne_one hm
  exact ⟨fun k => Classical.choice ((P k).decide_all hv
    (fun o _ => oracle_submodular A o) (hread k))⟩

variable (Q : Decisions A P)

def families (k : Entries χ γ n) (i : kinds G a ζ d k) : A.Windows (Rows (n^2)) :=
  Plan.windows A (Q k) i

def charge (o : Ω) := ∑ k, ∑ i, (families A P Q k i).charge (height G a ζ d k i) o

theorem actual (hr : Reset s G p lift c) (hq : D.q = p ∘ lift)
    (hs : ∀ u, Series s (G.outside u) (G.available u) (edge (G.scaled u) p)
      (G.factor u) a (ε u) ζ (b u) (d u) (v u))
    (hz : ∀ i j, ∃ k, edge G.base p (lift i) (lift j) ≤ 4 * |z k i - z k j|)
    (hβ : s.p (-1) ≤ Sparse.beta 4 (Fintype.card Z))
    (ha : 4 * a ≤ Sparse.beta 4 (Fintype.card Z))
    (hm : ∀ o ∈ A.ν.support, A.B o = A.integral z o + charge A P Q o) :
    A.Profile z (extra G lift a ε ζ d v) (families A P Q) (height G a ζ d)
      (bill A (fun k => (P k).survey)) :=
  profile A (fun k => (P k).survey) hr hq hs hz hβ ha
    (tolerance_pos n).le (tolerance_cost n) _ _ hm
    (fun o ho k => Plan.rounding A (Q k) o ho)

end
end SFM.LiveProgress.Strips
