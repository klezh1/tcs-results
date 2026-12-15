module

public import SFM.PriceTransportSelection

/-!
# Simultaneous transport calibration and fresh draws

One public finite menu implements the best of r+1 independent
calibrations, followed by an arbitrary measured continuation. In
particular it can run a fresh signed draw, with the cap controlled
simultaneously for every pair of actual orders. All query counts
are worst-case, not amortized.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset SlabSlack MeasuredSample Pass Path Interleave
open scoped Classical
noncomputable section

variable {α β ι T I : Type} [DecidableEq α] (A : ι → Finset α) (P : Finset α)
    (u v : List ι)

theorem Pilot.reads_perm (p : Pilot ι) (h : v.Perm u) :
    p.reads A P v = p.reads A P u := by
  have he : p.corners A P v = p.corners A P u := by
    funext n
    have ht : [v].flatten.Perm [u].flatten := by simpa using h
    unfold corners front back
    rw [cover_perm A (ht.filter (p.mask n)), cover_perm A (ht.filter (fun i => !p.mask n i))]
  rw [reads, reads, he]

theorem Pilot.cap_nonneg (p : Pilot ι) (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    {f : Table α} (hf : IsSubmodular f) : 0 ≤ p.cap A P u f :=
  mul_nonneg (by norm_num) (sum_nonneg fun j hj =>
    mul_nonneg (p.pos j (mem_range.mp hj)).le
      (mass_nonneg hf P (Pass.disjoint A _ _ ha)))

namespace Board
variable [Fintype T] {D : T → T → ℝ} {L : ℕ}
  (g : Fields T D L) (tile : ι → T)

def cost (t : ℝ) := (g.pilot tile t).cap A P u

def setup : ℕ → Goal α ℝ := Selection.best g.lottery (g.cost A P u tile)

def overhead (T : Type) [Fintype T] (L r : ℕ) := (r+1) * (4 * passes (Fintype.card T) L)

/-- The simultaneously valid cap fails with exponentially small
probability. The target uses the true transport diameter of the
quotient, but neither the pilot nor the policy needs its value. -/
theorem guarantee [DecidableEq T] (hd : Anchor.Geometry univ D)
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (r : ℕ) (f : Table α) (hf : IsSubmodular f) :
    g.setup A P u tile r f (fun t =>
      if 8 * passes (Fintype.card T) L * diameter D (quotient A P u tile f) <
        (g.pilot tile t).cap A P u f then 1 else 0) ≤ (1/2)^(r+1) := by
  have h := Selection.tail g.lottery (g.cost A P u tile) r f
    (fun t _ => (g.pilot tile t).cap_nonneg A P u ha hf) (g.calibration tile A P u hd f)
  rw [show 4 * (2 * (passes (Fintype.card T) L : ℝ) * diameter D (quotient A P u tile f)) =
    8 * passes (Fintype.card T) L * diameter D (quotient A P u tile f) by ring] at h
  exact h

variable [Fintype α] (hr : ∀ t, (g.pilot tile t).Rational)
  {h : History α} {q : ℕ} {D' : Decoder α β}

include hr in
theorem continuation (r : ℕ) (v : ℝ → Goal α β)
    (hv : ∀ t ∈ g.lottery.support, ∀ l : History α, h ⊆ l →
      (g.pilot tile t).reads A P u ⊆ l → Compiles l q D' (v t)) :
    Compiles h (q + overhead T L r) D' (fun f z =>
      g.setup A P u tile r f (fun t => v t f z)) := by
  refine Selection.compile g.lottery (g.cost A P u tile)
    (fun t => (g.pilot tile t).reads A P u) v ?_ ?_ hv r
  · exact fun t _ => (g.pilot tile t).cap_measured A P u (hr t) (List.Subset.refl _)
  · intro t _
    rw [Pilot.reads_length, g.length tile]

include hr in
theorem compile_setup (r : ℕ) :
    Compiles h (overhead T L r) (pair (discrete α ℝ) (scalar α))
      (fun f z => g.setup A P u tile r f (fun t => z (t,(g.pilot tile t).cap A P u f))) := by
  rw [← Nat.zero_add (overhead T L r)]
  refine g.continuation A P u tile hr r (fun t f z => z (t,(g.pilot tile t).cap A P u f)) ?_
  intro t _ l _ hl
  obtain ⟨a,ha,hval⟩ := (g.pilot tile t).cap_measured A P u (hr t) hl
  have hm := ha.map (fun c => (t,c))
  refine (Compiles.result (q := 0) (D := pair (discrete α ℝ) (scalar α)) hm
    (fun _ he f => ⟨trivial, FiniteMenu.support_mono (hval f).1 (fun _ hq => he hq)⟩)).congr ?_
  exact fun f _ z => congrArg (fun c => z (t,c)) (hval f).2

variable [DecidableEq ι] [Fintype ι] (w : List ι)
    (π : ι → I) (x : I)
    (record : ∀ t, Table α → (g.pilot tile t).Outcome → ℕ)

include hr in
theorem compile_draw (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hu : u.Perm v) (hw : w.Perm u) {d : ℕ} (hl : u.length ≤ 2^d) (r : ℕ) :
    Compiles h (8*d+4 + overhead T L r) (reader α I) (fun f z =>
      g.setup A P w tile r f
        (fun t => ((g.pilot tile t).draw A P u v π x id (record t)).payoff f z)) := by
  refine g.continuation A P w tile hr r
    (fun t => ((g.pilot tile t).draw A P u v π x id (record t)).payoff) ?_
  intro t _ l _ hl'
  rw [Pilot.reads_perm A P u w _ hw] at hl'
  exact (g.pilot tile t).paid A P u v π x (hr t) hl' ha hu hl (record t)

end Board
end
end SFM.PriceTransport
