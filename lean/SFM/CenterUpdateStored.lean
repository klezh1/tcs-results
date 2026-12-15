module

public import SFM.CenterUpdateMeasurements
public import SFM.CenterUpdateForecast
public import SFM.SlabLocalStored

/-!
# Using one paid birth sample on all surviving rows

The controller needs only the original width forms and sampled
incumbent. The birth filter may have tested a better incumbent. Its
address remains paid and its low slabs still obey the birth tail cap.
No remeasurement of a width after a quotient step is needed.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Projection
open Finset Slab SlabSlack Kernels FiniteMenu RestrictionAudit Interleave FilterTail
open LiveProgress SlabLocal
open scoped Classical
noncomputable section

variable {L Ω β : Type} [Fintype L] [Fintype Ω] [LinearOrder β] {s : Budget.Scale}
    {n : ℕ} {g : Ground n} {A : RestrictionAudit.Epoch g Ω}
    {E : Host.Epoch s n (Index g.size) L Ω} {R T : E.Row} {Z : Finset (Index g.size)}
    {W : E.Watch R T Z} (J : Projection W A.live)
    {ν : Law Ω} {f : Ω → Finset (Fin n) → ℝ} {M : Global n}
    {l : List (Finset (Fin n))} {D : Stored n E.initial.Survivor}
    (known : D.Known M g.labels J.old.layout l)
    (good : ∀ o ∈ ν.support, D.Good g.labels J.old.layout s (J.naming.size g) (f o))

include known in
theorem needed_paid (hc : ∀ t ∈ levels J.active.layout,
    expand A.restriction.labels (J.active.layout.cut t) ∈ l) :
    ∀ U ∈ needed J.active.layout A.restriction.labels, U ∈ l := by
  intro U h
  rcases mem_union.mp h with h | h
  · rcases mem_union.mp h with h | h
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      exact hc t ht
    · obtain ⟨z,_,rfl⟩ := mem_image.mp h
      exact (J.corners g.labels).start z ▸ (known.endpoints (back W z)).1
  · obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact (J.corners g.labels).finish z ▸ (known.endpoints (back W z)).2

include known in
theorem supported_width (z : W.current.Survivor) :
    D.width (back W z) ∈ M.measured ∧ (D.width (back W z)).Supported l :=
  ⟨known.measured _,known.paid _⟩

include good in
theorem current_width (o : Ω) (ho : o ∈ ν.support) :
    SlabLocal.Valid A.restriction.labels J.active.layout (f o)
      (D.valuesAt (f o) ∘ back W) :=
  J.calibrated g.labels (good o ho).calibrated

variable (reply : Reply ν f M.target l) (legal : ∀ o ∈ ν.support, IsSubmodular (f o))
    (valid : ∀ o ∈ ν.support, Retains A.restriction.labels (designated (f o)))
    (hc : ∀ t ∈ levels J.active.layout, expand A.restriction.labels (J.active.layout.cut t) ∈ l)

def reached (known : D.Known M g.labels J.old.layout l)
    (good : ∀ o ∈ ν.support, D.Good g.labels J.old.layout s (J.naming.size g) (f o))
    (reply : Reply ν f M.target l) (legal : ∀ o ∈ ν.support, IsSubmodular (f o))
    (valid : ∀ o ∈ ν.support, Retains A.restriction.labels (designated (f o)))
    (hc : ∀ t ∈ levels J.active.layout, expand A.restriction.labels (J.active.layout.cut t) ∈ l) :
    Site.Reached ν f M.target l A.restriction J.active.layout where
  reply := reply
  comparisons := M.differences_in.trans M.measured_in
  legal := legal
  valid := valid
  paid := J.needed_paid known hc
  L o := D.valuesAt (f o) ∘ back W
  widths o ho z S T hc := by
    rw [← mass_table]
    exact (J.current_width good o ho).upper z S T hc

theorem measured (o : Ω) (ho : o ∈ ν.support) :
    let H := J.reached known good reply legal valid hc
    SlabLocal.Valid A.restriction.labels J.active.layout (f o) (H.L o) ∧
      ∀ z, (D.width (back W z)).eval (f o) = H.L o z :=
  ⟨J.current_width good o ho,fun _ => rfl⟩

variable (H : Site.Reached ν f M.target l A.restriction J.active.layout)
    (r : Fin A.live.size ↪ β) (t : Scale J.active.Index)

def measurements
    (good : ∀ o ∈ ν.support, D.Good g.labels J.old.layout s (J.naming.size g) (f o))
    (B C : Ω → ℝ) (hn : ∀ o ∈ ν.support, 0 ≤ B o)
    (hC : ∀ o ∈ ν.support, Transport.W t.cost (balanced (H.site.visit r o).g) ≤ C o)
    {U : Finset (Fin n)} (hu : U ∈ l) (hb : ∀ o ∈ ν.support, f o U ≤ f o D.witness)
    (h : ∀ o ∈ ν.support, ¬J.naming.loss g f (fun a => f a U) o) :
    H.site.Measurements r t :=
  J.readings H r t (J.naming.size g) B C (tailCap s) hn hC hu
    (fun o ho => (good o ho).decrease (hb o ho))
    (fun o ho _ hz _ hi => J.naming.agreement g f (fun a => f a U) (h o ho) le_rfl hz hi)

end
end SFM.CenterUpdate.Host.Epoch.Projection
