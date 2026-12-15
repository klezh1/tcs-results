module

public import SFM.BaseFieldExteriorMetric
public import SFM.BaseFieldExteriorMasks
public import SFM.BaseFieldTieChoice

/-!
# Conditions for reusing a sparse comparison interval

Fine rows have the same stored list and locally compatible masks.
On coarse rows it suffices that the existing order already sorts both
key lists on the interval.
-/

@[expose] public section
namespace SFM.Sparse.Canon
open Finset BaseField BaseField.Slots BaseField.Scene Repair
noncomputable section

variable {s : Budget.Scale} {Y Z : Type} {n N l : ℕ} {a b u h C : ℝ}

structure Common (K K' : Canon s Y Z n N l a b u h C) (L : List (Fin l)) : Prop where
  q : K.q = K'.q
  tie : K.tie = K'.tie
  fine : K.Fine
  fine' : K'.Fine
  masks : Slots.Exterior N b u K.q K.main K.F K.G K'.q K'.main K'.F K'.G L

variable [Fintype Y] [Fintype Z] {K K' : Canon s Y Z n N l a b u h C}
   {L M : List (Fin l)}

def Exterior (K K' : Canon s Y Z n N l a b u h C) (L : List (Fin l)) :=
  K.Common K' L ∨
    L.Pairwise (fun i j => K.scene.key j ≤ K.scene.key i) ∧
    L.Pairwise (fun i j => K'.scene.key j ≤ K'.scene.key i)

omit [Fintype Y] [Fintype Z] in
theorem Common.subset (e : K.Common K' L) (h : M ⊆ L) : K.Common K' M :=
  { e with masks := e.masks.subset h }

theorem Exterior.sublist (e : K.Exterior K' L) (h : M.Sublist L) : K.Exterior K' M :=
  e.imp (fun g => g.subset h.subset) (fun g => ⟨g.1.sublist h,g.2.sublist h⟩)

theorem Common.sorted (e : K.Common K' L) :
    K.scene.sorted L = K'.scene.sorted L := e.masks.sorted

theorem ordered_self (e : L.Pairwise (fun i j => K.scene.key j ≤ K.scene.key i)) :
    K.scene.sorted L = L := by
  apply Runs.order_self (key := K.scene.key) (ks := K.scene.keys)
  · exact keys_ordered
  · exact fun i _ => keys_mem i
  · exact e

theorem Exterior.sorted (e : K.Exterior K' L) :
    K.scene.sorted L = K'.scene.sorted L := by
  rcases e with e | ⟨g,g'⟩
  · exact e.sorted
  · rw [ordered_self g,ordered_self g']

end
end SFM.Sparse.Canon
