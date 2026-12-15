module

public import SFM.RestrictionAuditSignedLaunch

/-!
# A graph for the balancing dummy

Use the ordinary recorded bit for each representative and the constant
zero bit for the dummy. An edge incident to the dummy may instead
read either fixed label. A shortest admissible route can only be cheaper
than the direct edge or the two-edge route through the dummy.
-/

@[expose] public section
namespace SFM.PriceTransport.Register
open Movement RelativeGain RestrictionAudit
open scoped Classical
noncomputable section

variable {Ω I L J : Type} [Fintype Ω] {Z : J → Type}
  (μ : Resample.Law Ω) (X : L → Ω → Bool) (R : Records Ω J Z)
  (G : Ω → Prop) (s : Budget.Scale)

def link := LocalEdge μ X R G (factors s) (s.p (-960000)) ((s.n / s.p 320000) / 2)

def balancedBits (label : I → L) : Option I → Ω → Bool
  | none => fun _ => false
  | some i => X (label i)

def graph (label : I → L) (i j : Option I) (d : ℝ) :=
  ∃ x y, SameBitMotion (balancedBits X label i) (X x) ∧
    SameBitMotion (balancedBits X label j) (X y) ∧ link μ X R G s x y d

theorem graph_ok (label : I → L) :
    LocalAdmissible μ X R G (factors s) (balancedBits X label) (graph μ X R G s label)
      (s.p (-960000)) ((s.n / s.p 320000) / 2) :=
  fun _ _ _ e => e

theorem graph_nonnegative {label : I → L} {i j : Option I} {d : ℝ}
    (h : Movement.Path (graph μ X R G s label) i j d) : 0 ≤ d := by
  induction h with
  | stay => exact le_rfl
  | step e _ ih =>
    obtain ⟨_,_,_,_,he⟩ := e
    exact add_nonneg he.1 ih

variable {μ X R G s} {label : I → L} {D : I → I → ℝ} {ρ : I → ℝ}

structure Routes (μ : Resample.Law Ω) (X : L → Ω → Bool) (R : Records Ω J Z)
    (G : Ω → Prop) (s : Budget.Scale) (label : I → L) (D : I → I → ℝ) (ρ : I → ℝ) : Prop where
  direct : ∀ i j, link μ X R G s (label i) (label j) (D i j)
  via : ∀ i, ∃ b, (∃ c, X b = fun _ => c) ∧
    link μ X R G s (label i) b (ρ i) ∧ link μ X R G s b (label i) (ρ i)

namespace Routes
variable (A : Routes μ X R G s label D ρ)

include A

theorem both (i : I) : graph μ X R G s label (some i) none (ρ i) ∧
    graph μ X R G s label none (some i) (ρ i) := by
  obtain ⟨b,hb,hi,hi'⟩ := A.via i
  have ht : SameBitMotion (balancedBits X label none) (X b) :=
    Or.inr ⟨⟨false,rfl⟩,hb⟩
  exact ⟨⟨_,_,Or.inl rfl,ht,hi⟩,⟨_,_,ht,Or.inl rfl,hi'⟩⟩

theorem path (i j : Option I) : Movement.Path (graph μ X R G s label) i j (Travel.cost D ρ i j) := by
  have direct {i j d} (h : graph μ X R G s label i j d) :
      Movement.Path (graph μ X R G s label) i j d :=
    (add_zero d) ▸ Movement.Path.step h (.stay j)
  cases i <;> cases j
  · exact .stay _
  · exact direct (A.both _).2
  · exact direct (A.both _).1
  · rename_i i j
    rw [Travel.cost]
    rcases min_choice (D i j) (ρ i + ρ j) with he | he <;> rw [he]
    · exact direct ⟨_,_,Or.inl rfl,Or.inl rfl,A.direct i j⟩
    · exact .step (A.both i).1 (direct (A.both j).2)

theorem distance (i j : Option I) :
    Movement.distance (graph μ X R G s label) i j ≤ Travel.cost D ρ i j :=
  csInf_le ⟨0,fun _ h => graph_nonnegative _ _ _ _ _ h⟩ (A.path i j)

end Routes
end
end SFM.PriceTransport.Register
