module
public import SFM.SparseCanonMatch
public import SFM.RepairPortInverse

/-! # Carrying anchor containment to another active list -/

@[expose] public section
namespace SFM.Repair.Port
open Finset BaseField
noncomputable section

variable {n n' : ℕ} {α α' ι ι' : Type} [DecidableEq α] [DecidableEq α']
  (L : Port (Fin n) α ι) (L' : Port (Fin n') α' ι')
  {a u : Word n} {a' u' : Word n'} {pool : List (Instruction α' ι')}

theorem push_subset (e : n = n') (hi : Function.Injective L.side)
    (ha : castWord e a = a') (hu : castWord e u = u')
    (h : a.map (fun I => (L.push I).anchor) ⊆ u.map (fun I => (L.push I).anchor))
    (h' : u'.map (fun I => (L'.push I).anchor) ⊆ pool) :
    a'.map (fun I => (L'.push I).anchor) ⊆ pool := by
  subst n'
  change a = a' at ha
  change u = u' at hu
  subst a' u'
  intro I hI
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hI
  obtain ⟨K,hK,he⟩ := List.mem_map.mp (h (List.mem_map_of_mem hJ))
  apply h'
  refine List.mem_map.mpr ⟨K,hK,?_⟩
  rw [← L'.anchor K,← L'.anchor J,(L.anchor_iff hi K J).mp he]

end
end SFM.Repair.Port
