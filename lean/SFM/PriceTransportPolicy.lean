module

public import SFM.PriceTransportMeasure
public import SFM.MeasuredSampleBuildsGrid

/-!
# From signed pair laws to policies on finite sign menus

The decoder returns the two discrete endpoints and an affine expression
for the true coefficient. An expression may use precisely the paid
addresses. The raw coefficient itself is never assumed public.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset SlabSlack MeasuredSample
open scoped Classical
noncomputable section

variable {α I J : Type}

abbrev Reading (I : Type) := (I × I) × ℝ

def reader (α I : Type) [Fintype α] : Decoder α (Reading I) :=
  pair (discrete α (I × I)) (scalar α)

namespace PairDraw
variable (d : PairDraw (Table α) I)

def output (f : Table α) (a : Fin d.n) : Reading I :=
  ((d.left f a, d.right f a), d.coeff f a)

def payoff : Goal α (Reading I) := fun f g =>
  ∑ a, d.prob f a * g (d.output f a)

theorem payoff_make {K : Type} [Fintype K] (p : Table α → K → ℝ)
    (record : Table α → K → ℕ) (l r : Table α → K → I) (c : Table α → K → ℝ)
    (f : Table α) (g : Reading I → ℝ) :
    (make p record l r c).payoff f g = ∑ z : K, p f z * g ((l f z,r f z),c f z) :=
  (Fintype.equivFin K).symm.sum_comp (fun z => p f z * g ((l f z,r f z),c f z))

end PairDraw

variable [Fintype α] {h : History α} {q : ℕ}

theorem return_pair {x y : I} {u : Table α → ℝ} (hu : Measured h u) [DecidableEq α] :
    Compiles h q (reader α I) (fun f g => g ((x,y),u f)) := by
  obtain ⟨a,ha,hval⟩ := hu
  have hm := ha.map (fun c => ((x,y),c))
  refine (Compiles.result (q := q) (D := reader α I) hm
    (fun _ hl f => ⟨trivial, FiniteMenu.support_mono (hval f).1 (fun _ hq => hl hq)⟩)).congr ?_
  intro f _ g
  exact congrArg (fun z => g ((x,y),z)) (hval f).2

namespace Mixture

variable [Fintype J] (d : J → PairDraw (Table α) I)
    (w M : J → Table α → ℝ) (x : I)

def branch (j : J) : Goal α (Reading I) := fun f g =>
  ∑ k, (d j).prob f k * g (((d j).left f k, (d j).right f k),
    coeff d w M f (some ⟨j,k⟩))

def weights (j : J) (f : Table α) := w j f * M j f

variable (record : Table α → Tag d → ℕ)

omit [Fintype α] in
theorem payoff_select (f : Table α) (g : Reading I → ℝ) :
    (mix d w M x record).payoff f g =
    Choice.select univ (weights w M) (branch d w M) (fun _ g => g ((x,x),0)) f g := by
  rw [mix, PairDraw.payoff_make, Fintype.sum_option, Fintype.sum_sigma, Choice.select]
  have he : ∑ j, weights w M j f = total w M f := rfl
  rw [he]
  by_cases ht : total w M f = 0
  · simp [mass, left, right, coeff, ht]
  · simp only [mass, left, right, ht, ↓reduceIte, zero_mul, zero_add, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [branch, mul_sum, sum_div]
    exact sum_congr rfl fun k _ => by unfold weights; ring

variable [DecidableEq α]

/-- Branching on measured weighted caps implements exactly the law of
the rescaled mixture, including the dummy branch at zero. -/
theorem compile (hm : ∀ j, Measured h (weights w M j))
    (hn : ∀ f, IsSubmodular f → ∀ j, 0 ≤ weights w M j f)
    (hv : ∀ j, Compiles h q (reader α I) (branch d w M j)) :
    Compiles h q (reader α I) (mix d w M x record).payoff := by
  have hz := return_pair (q := q) (x := x) (y := x) (Measured.zero h)
  exact (Choice.compile (S := univ) (fun j _ => hm j) (fun f hf j _ => hn f hf j)
    (fun j _ => hv j) hz).congr fun f _ g => (payoff_select d w M x record f g).symm

end Mixture

namespace Pilot
variable {ι : Type} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (p : Pilot ι) (A : ι → Finset α) (P : Finset α) (u v : List ι)
    (π : ι → I) (x : I)

abbrev parts := p.part A P u v π x (id : Table α → _)
abbrev terms := p.term A P u v (id : Table α → _)

omit [Fintype ι] [DecidableEq ι] in
theorem weight_measured (hr : p.Rational) (hh : p.reads A P u ⊆ h)
    (hu : u.Perm v) (j : p.Step) :
    Measured h (Mixture.weights p.unit (p.terms A P u v) j) := by
  unfold Mixture.weights
  simp only [unit, one_mul]
  exact p.term_measured A P u v hr hh hu j

omit [Fintype α] [Fintype ι] [DecidableEq ι] in
theorem weight_nonneg (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (f : Table α) (hf : IsSubmodular f) (j : p.Step) :
    0 ≤ Mixture.weights p.unit (p.terms A P u v) j f := by
  rw [Mixture.weights, unit, one_mul]
  exact p.term_nonneg A P u v id ha j f hf

end Pilot
end
end SFM.PriceTransport
