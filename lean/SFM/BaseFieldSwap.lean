module

public import SFM.BaseFieldOrder
public import SFM.Pressure

/-!
# The gain of an adjacent exchange

The two adjacent runs are lists of arbitrary atoms, with scores read
from any choice of representatives. Surrounding atoms can be kept in
the expression. Repeated representatives do not affect the identities.
-/

@[expose] public section
noncomputable section
namespace SFM.BaseField.Slots
open Finset Interleave

variable {α ι β : Type*} [DecidableEq α] (A : ι → Finset α) (r : ι → β)
  {f : Finset α → ℝ} {L R : List ι}

/-- The price of the scan against the given score vector. -/
def priceScan (f : Finset α → ℝ) (P : Finset α) (v : β → ℝ) (l : List ι) :=
  scan A (price A f (v ∘ r)) P l

theorem swap_price (f : Finset α → ℝ) (P : Finset α) (v : β → ℝ) (a b L R : List ι) :
    priceScan A r f P v (a ++ (R ++ L) ++ b) -
      priceScan A r f P v (a ++ (L ++ R) ++ b) =
    grid A (fun Q i j ↦ cell A f Q i j * (v (r j) - v (r i))) (P ∪ cover A a) L R := by
  have he : priceScan A r f P v (a ++ (R ++ L) ++ b) -
      priceScan A r f P v (a ++ (L ++ R) ++ b) =
      priceScan A r f (P ∪ cover A a) v (R ++ L) -
        priceScan A r f (P ∪ cover A a) v (L ++ R) := by
    simp only [priceScan,scan_append,cover_append]
    rw [union_comm (cover A R)]
    ring
  rw [he,priceScan,priceScan,swap_blocks]
  exact grid_congr A _ fun Q i _ j _ ↦ exchange_price A f (v ∘ r) Q i j

/-- When the priority gap is constant throughout the rectangle, its
total gain is the gap times its four-corner mass. -/
theorem swap_price_const (f : Finset α → ℝ) (P : Finset α) (v : β → ℝ)
    (a b : List ι) {c : ℝ} (h : ∀ i ∈ L, ∀ j ∈ R, v (r j) - v (r i) = c) :
    priceScan A r f P v (a ++ (R ++ L) ++ b) -
      priceScan A r f P v (a ++ (L ++ R) ++ b) =
    mass f (P ∪ cover A a) (cover A L) (cover A R) * c := by
  rw [swap_price,← grid_mass,← Pressure.grid_mul]
  refine grid_congr A _ ?_
  intro Q i hi j hj
  rw [h i hi j hj]

/-- The score deviation may vary over the rectangle. -/
theorem swap_price_bound (hf : IsSubmodular f) (P : Finset α) (v : β → ℝ)
    (a b : List ι) (hd : Disjoint (cover A L) (cover A R))
    {c : ℝ} (h : ∀ i ∈ L, ∀ j ∈ R, |v (r i) - v (r j)| ≤ c) :
    |priceScan A r f P v (a ++ (R ++ L) ++ b) -
      priceScan A r f P v (a ++ (L ++ R) ++ b)| ≤
    mass f (P ∪ cover A a) (cover A L) (cover A R) * c := by
  have ht (Q : Finset α) (i : ι) (hi : i ∈ L) (j : ι) (hj : j ∈ R) :
      |cell A f Q i j * (v (r j) - v (r i))| ≤ cell A f Q i j * c := by
    have hc := cell_nonneg A hf hd Q hi hj
    rw [abs_mul,abs_of_nonneg hc,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (h i hi j hj) hc
  rw [swap_price,← grid_mass,← Pressure.grid_mul,abs_le,neg_le,← grid_neg]
  exact ⟨grid_mono A _ (fun Q i hi j hj ↦ (neg_le_abs _).trans (ht Q i hi j hj)),
    grid_mono A _ (fun Q i hi j hj ↦ (le_abs_self _).trans (ht Q i hi j hj))⟩

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z]
    {N : ℕ} {a b u h : ℝ} {q : X → ℝ} {z : Z → X → ℝ} {F G : Finset X}

/-- A run is uniform in its priority key. Its fine slots may differ. -/
def sameKey (N : ℕ) (b u : ℝ) (q : X → ℝ) (z : Z → X → ℝ)
    (F G : Finset X) (i j : X) : Prop :=
  category F G i = category F G j ∧ tally N b u q z i = tally N b u q z j

theorem sameKey.priority_eq {i j : X} (hs : sameKey N b u q z F G i j) (h : ℝ) :
    priority N b u h q z F G i = priority N b u h q z F G j := by
  rw [priority,priority,hs.1,hs.2]

theorem sameKey.inversion {i j k l : X} (hi : sameKey N b u q z F G i k)
    (hj : sameKey N b u q z F G j l) (hkl : invertedPair N b u q z F G k l) :
    invertedPair N b u q z F G i j := by
  rw [invertedPair,hi.1,hj.1,hi.2,hj.2]
  exact hkl

namespace Tracks
variable [Nonempty Z] (t : Tracks N a b u q z)
  (hh : u ≤ h) (hq : ∀ i j, q i - q j ≤ 2*h)
include t hh hq

/-- A strict inversion of two adjacent runs loses at most twice its
priority gain in the original scores. The same gain pays the extra
count-range term in the transport calibration. -/
theorem swap_gain (hf : IsSubmodular f) (P : Finset α) (r : ι → X)
    (pre post : List ι) (hd : Disjoint (cover A L) (cover A R))
    {i j : X} (hl : ∀ x ∈ L, sameKey N b u q z F G (r x) i)
    (hr : ∀ y ∈ R, sameKey N b u q z F G (r y) j)
    (ho : ∀ x ∈ L, ∀ y ∈ R, q (r y) ≤ q (r x))
    (hi : invertedPair N b u q z F G i j) :
    let c := mass f (P ∪ cover A pre) (cover A L) (cover A R)
    let v := priority N b u h q z F G
    let gain := priceScan A r f P v (pre ++ (R ++ L) ++ post) -
      priceScan A r f P v (pre ++ (L ++ R) ++ post)
    gain = c * (v j - v i) ∧
    0 ≤ gain ∧
    c * step F G h u i j ≤ gain ∧
    u * (|(tally N b u q z i:ℝ) - tally N b u q z j| + 2) * c ≤ 8 * mult Z * gain ∧
    |priceScan A r f P q (pre ++ (R ++ L) ++ post) -
      priceScan A r f P q (pre ++ (L ++ R) ++ post)| ≤ 2 * gain := by
  dsimp only
  have hc := mass_nonneg hf (P ∪ cover A pre) hd
  have he := t.merge_gain hh hq hi
  have hs : 0 ≤ step F G h u i j := by
    rw [step]
    exact ite_nonneg (t.positive.le) (t.positive.le.trans hh)
  have hp (x : ι) (hx : x ∈ L) (y : ι) (hy : y ∈ R) :
      priority N b u h q z F G (r y) - priority N b u h q z F G (r x) =
        priority N b u h q z F G j - priority N b u h q z F G i := by
    rw [(hr y hy).priority_eq,(hl x hx).priority_eq]
  have hq' (x : ι) (hx : x ∈ L) (y : ι) (hy : y ∈ R) :
      |q (r x) - q (r y)| ≤ 2 * step F G h u i j := by
    have hxy := t.merge_span hq (ho x hx y hy) ((hl x hx).inversion (hr y hy) hi)
    rwa [step,(hl x hx).1,(hr y hy).1,← step] at hxy
  rw [swap_price_const A r f P _ pre post hp]
  have hgain := mul_le_mul_of_nonneg_left he.1 hc
  refine ⟨rfl,mul_nonneg hc (hs.trans he.1),hgain,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right he.2 hc]
  · exact (swap_price_bound A r hf P q pre post hd hq').trans (by linarith only [hgain])

end Tracks
end SFM.BaseField.Slots
end

