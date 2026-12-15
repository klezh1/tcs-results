module

public import SFM.MeasuredSampleMinor

/-!
# Reusing sign and scalar measurements after a change of coordinates
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset Kernels FiniteMenu
open scoped Classical
noncomputable section

variable {α β γ : Type} [Fintype α] [Fintype β]
    {φ : Finset β → Finset α} {o : Option (Finset α)}
    {h : History α} {l : History β}

theorem Mapped.public {u : Table β → γ} (hp : Mapped φ o h l) (hu : Public l u) :
    Public h (fun f => u (localTable φ o f)) := by
  obtain ⟨F,hF⟩ := hu
  refine ⟨projections (Finset α) (FiniteMenu.forms (menu F)), fun G hG t ht f g he => ?_⟩
  let e := Projected.of_subset (menu F) φ o hG
  have hu' := hp.mono ht
  refine hF F (Subset.refl _) l (List.Subset.refl _) _ _ ?_
  exact (e.decode_eq hu'.1 hu'.2 f).symm.trans
    ((congrArg (e.decode l) he).trans (e.decode_eq hu'.1 hu'.2 g))

theorem Mapped.measured {u : Table β → ℝ} (hp : Mapped φ o h l) (hu : Measured l u) :
    Measured h (fun f => u (localTable φ o f)) := by
  obtain ⟨a,ha,hu⟩ := hu
  refine ⟨_, (hp.public ha).map (project φ o), fun f =>
    ⟨project_supported (hu _).1 hp.1 hp.2, ?_⟩⟩
  exact (eval_project _ _ _ _).trans (hu _).2

def imageReads (φ : Finset β → Finset α) (l : History β) := φ ∅ :: l.map φ

omit [Fintype α] [Fintype β] in
theorem image_mapped (hl : imageReads φ l ⊆ h) : Mapped φ (some (φ ∅)) h l :=
  ⟨fun _ ha => hl (List.mem_cons_of_mem _ (List.mem_map_of_mem ha)),
    offset_paid (hl List.mem_cons_self)⟩

end
end SFM.MeasuredSample
