module

public import SFM.InternalPriceExchange

/-!
# Telescoping signed price changes at the actual predecessors

An outer sampler is specified by the distribution of locations, before
the two endpoint coins are tossed. Its accounting condition involves
only the scalar paid to each four-corner location, including repetitions.
The canonical sign bases guarantee telescoping at individual coordinates.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Slab SlabSlack Interleave
open scoped Classical
noncomputable section

variable {α ι σ β K J Ω : Type*} [DecidableEq α] [LinearOrder β]
  (A : ι → Finset α) (r : α ↪ β) {f : Finset α → ℝ}

/-- The coefficient at coordinate x of the lifted price of a list. -/
def coefficient (f : Finset α → ℝ) (l : List ι) (x : α) :=
  scan A (fun P i => onAtom r f P (A i) x) ∅ l

theorem scan_lift {l : List ι} {b : α → ℝ} {P : Finset α}
    (hd : l.Pairwise (fun i j => Disjoint (A i) (A j)))
    (h : IsLift A r f b P l) (x : α) :
    scan A (fun Q i => onAtom r f Q (A i) x) P l =
      if x ∈ cover A l then b x else 0 := by
  induction l generalizing P with
  | nil => simp [scan, cover]
  | cons i l ih =>
    obtain ⟨hi, hd⟩ := List.pairwise_cons.mp hd
    rw [IsLift] at h
    rw [scan, ih hd h.2, cover]
    simp only [mem_union]
    by_cases hx : x ∈ A i
    · have hn := disjoint_left.mp (head_disjoint A hi) hx
      rw [onAtom_of_mem _ _ _ _ hx, ← h.1 ⟨x, hx⟩, ite_eq_right hn, add_zero,
        ite_eq_left (Or.inl hx)]
    · simp only [onAtom_of_notMem _ _ _ _ hx, zero_add, hx, false_or]

/-- A valid route explicitly identifies every sampled predecessor.
Different activation outcomes may use different routes. -/
inductive Route (S : K → Site α) : List ι → List ι → List K → Prop
  | stop (u : List ι) : Route S u u []
  | step {u v w : List ι} {i j : ι} {k : K} {l : List K}
      (hp : (S k).P = cover A u) (ha : (S k).A = A i) (hb : (S k).B = A j)
      (tail : Route S (u ++ j :: i :: v) w l) :
      Route S (u ++ i :: j :: v) w (k :: l)

def visits : List K → K → ℝ
  | [], _ => 0
  | j :: l, k => (if k = j then 1 else 0) + visits l k

theorem visits_nn (l : List K) (k : K) : 0 ≤ visits l k := by
  induction l with
  | nil => exact le_rfl
  | cons j l ih => rw [visits]; exact add_nonneg (by split <;> simp) ih

theorem changed (f : Finset α → ℝ) {u v : List ι} {i j : ι} {q : Site α}
    (hp : q.P = cover A u) (ha : q.A = A i) (hb : q.B = A j) (x : α) :
    coefficient A r f (u ++ j :: i :: v) x - coefficient A r f (u ++ i :: j :: v) x =
      q.change r f x := by
  simp only [coefficient, scan_append, empty_union, scan, Site.change, Site.gain, Site.loss,
    increase, hp, ha, hb, union_right_comm (cover A u) (A j) (A i)]
  ring

variable [Fintype K]

theorem telescope (f : Finset α → ℝ) {u v : List ι} {l : List K} {S : K → Site α}
    (h : Route A S u v l) (x : α) :
    ∑ k, visits l k * (S k).change r f x = coefficient A r f v x - coefficient A r f u x := by
  induction h with
  | stop => simp [visits]
  | @step u v w i j k l hp ha hb _ ih =>
    simp only [visits, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, ↓reduceIte, ih]
    linarith only [changed A r f (v := v) hp ha hb x]

/-- Expected multiplicity of a location under the activation law. -/
def flow (μ : SlabSlack.Law J) (route : J → List K) (k : K) :=
  μ.mean fun j => visits (route j) k

variable [Fintype α] [Fintype ι] [DecidableEq ι] {D : Layout α ι σ}

/-- The scalar balance is a statement solely about the outer sample
and four-corner masses. A location with zero mass can be skipped. -/
def Balanced (B : Batch α K) (f : Finset α → ℝ) (μ : SlabSlack.Law J)
    (route : J → List K) : Prop :=
  ∀ k, B.weights.mass k * B.scalar k = flow μ route k * (B.sites k).amount f

theorem location_mean (B : Batch α K) (hf : IsSubmodular f) (μ : SlabSlack.Law J)
    (route : J → List K) (h : Balanced B f μ route) (x : α) :
    B.mean r f x = μ.mean (fun j => ∑ k, visits (route j) k * (B.sites k).change r f x) := by
  unfold SlabSlack.Law.mean
  simp only [mul_sum]
  rw [sum_comm (s := μ.support)]
  refine sum_congr rfl fun k _ => ?_
  simp only [← mul_assoc, ← sum_mul]
  change _ = flow μ route k * (B.sites k).change r f x
  by_cases hz : (B.sites k).amount f = 0
  · rw [(B.sites k).zero_change r hf hz, zero_div, mul_zero, zero_mul, mul_zero]
  · rw [mul_right_comm, h k, mul_assoc, mul_div_cancel₀ _ hz]

theorem coordinate_eq (D : Layout α ι σ) {l : List ι} (h : l.Perm D.order)
    {b : α → ℝ} (hl : IsLift D.A r f b ∅ l) (x : α) :
    coefficient D.A r f l x = b x := by
  have hp := Competitor.partition_of_perm D h
  rw [coefficient, scan_lift D.A r (hp.pairwise D.A) hl, hp.full, ite_eq_left (mem_univ _)]

theorem lifted_mean (B : Batch α K) (v : Visit D r) (μ : SlabSlack.Law J)
    (π : J → List ι) (b : J → α → ℝ)
    (hπ : ∀ j ∈ μ.support, (π j).Perm D.order)
    (hb : ∀ j ∈ μ.support, IsLift D.A r v.f (b j) ∅ (π j))
    (route : J → List K) (hr : ∀ j ∈ μ.support, Route D.A B.sites D.order (π j) (route j))
    (h : Balanced B v.f μ route) :
    B.mean r v.f = μ.vector b - v.b := by
  funext x
  rw [location_mean r B v.submodular μ route h]
  calc
    _ = μ.mean (fun j => b j x - v.b x) := by
      refine sum_congr rfl fun j hj => congrArg (μ.prob j * ·) ?_
      dsimp only
      rw [telescope D.A r v.f (hr j hj), coordinate_eq r D (hπ j hj) (hb j hj),
        coordinate_eq r D (.refl _) v.lift]
    _ = _ := by
      simp only [SlabSlack.Law.mean, mul_sub, sum_sub_distrib, ← sum_mul, μ.mass, one_mul,
        Pi.sub_apply, SlabSlack.Law.vector, average]

variable [Fintype σ] {q : Scale ι}

theorem routed_exchange (H : Family D r q Ω J) (B : Ω → Batch α K)
    (route : Ω → J → List K)
    (hr : ∀ o ∈ H.ν.support, ∀ j ∈ H.μ.support,
      Route D.A (B o).sites D.order (H.π o j) (route o j))
    (h : ∀ o ∈ H.ν.support, Balanced (B o) (H.V o).f H.μ (route o))
    (hc : ∀ o ∈ H.ν.support, ∀ j, |(B o).scalar j| ≤ H.R * H.B o) :
    (exchange H B).Spec H.θ H.changePrice (priceCap H) :=
  exchange_spec r H B (fun o ho => lifted_mean r (B o) (H.V o) H.μ (H.π o) (H.b o)
    (H.orders o ho) (H.prices o ho) (route o) (hr o ho) (h o ho)) hc

end
end SFM.InternalPrice
