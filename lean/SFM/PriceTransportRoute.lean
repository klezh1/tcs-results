module

public import SFM.PriceTransportEdge

/-!
# A single measured draw over multiple transport scales

At level j a mark with magnitude M j moves between two vertices at
distance at most R j. Choosing a level in proportion to R j times M j
and rescaling its mark therefore bounds every realized displacement.
The public rational radii make the final coefficient affine on each
decision path, even after an additional rescaling of the total bill.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset MeasuredSample Slab SlabSlack
open scoped Classical
noncomputable section

def point {Ω : Type*} (o : Ω) : SlabSlack.Law Ω :=
  ⟨{o}, fun _ => 1, fun _ _ => zero_le_one, by simp⟩

@[simp] theorem in_point {Ω : Type*} {o w : Ω} : w ∈ (point o).support ↔ w = o :=
  mem_singleton

namespace Route
variable {α ι J : Type} (p : J → ι → Option ι) (M : J → Table α → ℝ)
    (v : J → Goal α (Bucket.Mark ι)) (R : J → ℚ)

def unit (_ : J) (_ : Table α) : ℝ := 1

def bill (j : J) (f : Table α) : ℝ := R j * M j f

def magnitude (A : Table α → ℝ) (j : J) (f : Table α) :=
  if M j f = 0 then 0 else ((R j)⁻¹ : ℚ) * A f

theorem coef (A : Table α → ℝ) (j : J) (f : Table α) (z : Bucket.Mark ι) :
    Edge.coef (M j f) z / bill M R j f * A f = Edge.coef (magnitude M R A j f) z := by
  rcases z with _|⟨i,b⟩
  · simp [Edge.coef]
  · by_cases hm : M j f = 0
    · simp [Edge.coef,magnitude,hm]
    · have he : M j f / ((R j : ℝ) * M j f) = (R j : ℝ)⁻¹ := by
        rw [div_mul_eq_div_div_swap, div_self hm, one_div]
      cases b <;> simp [Edge.coef,magnitude,hm,bill,neg_div,he]

def applyLevel (A : Table α → ℝ) (j : J) : Goal α (Reading (Option ι)) := fun f g =>
  v j f (fun z => g (Edge.read (p j) (magnitude M R A j f) z))

variable [Fintype J]

def cost := Mixture.total unit (bill M R)

theorem cost_eq (f : Table α) : cost M R f = ∑ j, (R j : ℝ) * M j f := by
  simp [cost,Mixture.total,unit,bill]

variable [Fintype ι]

def parts (j : J) := Edge.draw (p j) (M j) (v j)

def draw : PairDraw (Table α) (Option ι) :=
  Mixture.mix (parts p M v) unit (bill M R) none (fun _ _ => 0)

variable {p M v R} {f : Table α}

omit [Fintype J] in
theorem mixture (hr : ∀ j, 0 < R j) (hm : ∀ j, 0 ≤ M j f) (hv : ∀ j, Realized (v j) f) :
    Mixture.Valid (parts p M v) unit (bill M R) (point f) := by
  refine ⟨fun j => Edge.valid _ _ _ ?_, fun _ _ _ => zero_le_one, ?_⟩
  · simp only [in_point, forall_eq]
    exact hv j
  · simp only [in_point, forall_eq]
    exact fun j => mul_nonneg (Rat.cast_nonneg.mpr (hr j).le) (hm j)

theorem valid (hr : ∀ j, 0 < R j) (hm : ∀ j, 0 ≤ M j f) (hv : ∀ j, Realized (v j) f) :
    (draw p M v R).Valid (point f) :=
  (mixture hr hm hv).mix _ _

theorem bound (hr : ∀ j, 0 < R j) (hm : ∀ j, 0 ≤ M j f) (hv : ∀ j, Realized (v j) f)
    (D : Option ι → Option ι → ℝ) (hc : ∀ j i, D (some i) (p j i) ≤ R j)
    (k : Fin (draw p M v R).n) :
    |(draw p M v R).coeff f k| * D ((draw p M v R).left f k) ((draw p M v R).right f k)
      ≤ cost M R f := by
  refine (mixture (p := p) hr hm hv).bound D ?_ none (fun _ _ => 0) f (by simp) k
  simp only [in_point, forall_eq]
  exact fun j => Edge.bound _ _ _ D (Rat.cast_nonneg.mpr (hr j).le) (hc j) (hm j)

theorem zero (hz : cost M R f = 0) (k : Fin (draw p M v R).n) : (draw p M v R).coeff f k = 0 := by
  suffices h : ∀ z, Mixture.coeff (parts p M v) unit (bill M R) f z = 0
    from h ((Fintype.equivFin _).symm k)
  rintro (_|⟨j,u⟩)
  · rfl
  · rw [Mixture.coeff, show Mixture.total unit (bill M R) f = 0 from hz, mul_zero]

theorem mean [DecidableEq ι] (hr : ∀ j, 0 < R j) (hm : ∀ j, 0 ≤ M j f)
    (hv : ∀ j, Realized (v j) f) (i : Option ι) :
    (draw p M v R).mean f i =
      ∑ j, Travel.edge (p j) (fun k => v j f (Bucket.value (M j f) k)) i := by
  refine ((mixture (p := p) hr hm hv).mean ?_ none (fun _ _ => 0) f (by simp) i).trans ?_
  · simp only [in_point, forall_eq]
    intro j he
    exact Edge.zero _ _ _ ((mul_eq_zero.mp he).resolve_left
      (Rat.cast_ne_zero.mpr (hr j).ne'))
  · refine sum_congr rfl fun j _ => ?_
    rw [unit,one_mul]
    exact Edge.mean _ _ _ (hv j) i

theorem branch_law (j : J) (hv : Realized (v j) f) (g : Reading (Option ι) → ℝ) :
    Mixture.branch (parts p M v) unit (bill M R) j f g =
      applyLevel p M v R (cost M R) j f g := by
  let H (z : Bucket.Mark ι) := probability (v j) f z *
    g ((Edge.child z,Edge.parent (p j) z),Edge.coef (M j f) z / bill M R j f * cost M R f)
  refine ((Fintype.equivFin (Bucket.Mark ι)).symm.sum_comp H).trans ?_
  unfold H applyLevel
  simp_rw [coef]
  exact hv.law _

section Paid
variable [Fintype α] {h : History α} {q : ℕ}

omit [Fintype ι] in
theorem measured (hm : ∀ j, Measured h (M j)) : Measured h (cost M R) := by
  have he : cost M R = fun f => ∑ j, (R j : ℝ) * M j f := funext (cost_eq M R)
  rw [he]
  exact Choice.measured_sum (S := univ) (w := bill M R) (fun j _ => (hm j).scale (R j))

omit [Fintype J] [Fintype ι] in
theorem measured_mag {A : Table α → ℝ} {j : J} (hm : Measured h (M j))
    (ha : Measured h A) : Measured h (magnitude M R A j) := by
  have hz : Public h (fun f => M j f = 0) := by
    simpa only [le_antisymm_iff] using (hm.le (Measured.zero h)).map₂
      ((Measured.zero h).le hm) And
  exact Measured.branch hz (Measured.zero h) (ha.scale (R j)⁻¹)

variable [DecidableEq α]

theorem compile (hr : ∀ j, 0 < R j) (hm : ∀ j, Measured h (M j))
    (hn : ∀ f, IsSubmodular f → ∀ j, 0 ≤ M j f)
    (hv : ∀ j, Compiles h q (discrete α (Bucket.Mark ι)) (v j)) :
    Compiles h q (reader α (Option ι)) (draw p M v R).payoff := by
  apply Mixture.compile
  · intro j
    rw [show Mixture.weights unit (bill M R) j = bill M R j by
      funext f; simp [Mixture.weights,unit]]
    exact (hm j).scale (R j)
  · intro f hf j
    rw [Mixture.weights, unit, one_mul]
    exact mul_nonneg (Rat.cast_nonneg.mpr (hr j).le) (hn f hf j)
  · intro j
    have hc := Edge.paid (p j) (magnitude M R (cost M R) j) (v j)
      (measured_mag (hm j) (measured hm)) (hv j)
    exact hc.congr fun f hf g => (branch_law j (realized (hv j) hf) g).symm

end Paid
end Route
end
end SFM.PriceTransport
