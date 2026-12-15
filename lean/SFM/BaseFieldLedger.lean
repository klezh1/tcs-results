module

public import SFM.BaseFieldInstruction

/-!
# Certificates for a list of angular comparisons

A list of measured comparisons is sound when the changes of every
prefix-dependent statistic add to the requested change. The definition
also records that the prefix of each comparison is a genuine union of
earlier atoms. Sequential composition and concatenation are special cases.
The terminal crossing can instead use the exact grid decomposition.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Interleave PriceTransport
noncomputable section

variable {α ι : Type} [DecidableEq α] {A : ι → Finset α} {P : Finset α}
  {u v w : List ι} {a b : List (Instruction α ι)}

def Instruction.diff (I : Instruction α ι) (A : ι → Finset α) (F : Finset α → ι → ℝ) :=
  scan A F I.pre I.newOrder - scan A F I.pre I.old

structure Ledger (A : ι → Finset α) (P : Finset α) (u v : List ι)
    (a : List (Instruction α ι)) : Prop where
  perm : u.Perm v
  prefixSet : ∀ I ∈ a, ∃ l, I.pre = P ∪ cover A l
  difference : ∀ F : Finset α → ι → ℝ,
    (a.map fun I => I.diff A F).sum = scan A F P v - scan A F P u
  interior : ∀ I ∈ a, I.old ⊆ u

namespace Ledger

theorem idle : Ledger A P u u [] :=
  ⟨.refl _, by simp, by simp, by simp⟩

theorem one (I : Instruction α ι) (he : I.pre = P) :
    Ledger A P I.old I.newOrder [I] := by
  refine ⟨I.perm, ?_, ?_, ?_⟩
  · intro J hj
    rw [List.mem_singleton.mp hj]
    exact ⟨[],by simp [cover,he]⟩
  · intro F
    simp [Instruction.diff,he]
  · intro J hj
    rw [List.mem_singleton.mp hj]

theorem join (h : Ledger A P u v a) (k : Ledger A P v w b) :
    Ledger A P u w (a ++ b) := by
  refine ⟨h.perm.trans k.perm,?_,?_,?_⟩
  · intro I hi
    exact (List.mem_append.mp hi).elim (h.prefixSet I) (k.prefixSet I)
  · intro F
    rw [List.map_append,List.sum_append,h.difference,k.difference]
    ring
  · intro I hi x hx
    rcases List.mem_append.mp hi with hi|hi
    · exact h.interior I hi hx
    exact h.perm.mem_iff.mpr (k.interior I hi hx)

theorem append {u' v' : List ι} (h : Ledger A P u v a)
    (k : Ledger A (P ∪ cover A u) u' v' b) :
    Ledger A P (u ++ u') (v ++ v') (a ++ b) := by
  refine ⟨h.perm.append k.perm,?_,?_,?_⟩
  · intro I hi
    rcases List.mem_append.mp hi with hi|hi
    · exact h.prefixSet I hi
    obtain ⟨l,hl⟩ := k.prefixSet I hi
    exact ⟨u ++ l, by rw [cover_append,← union_assoc,hl]⟩
  · intro F
    rw [List.map_append,List.sum_append,h.difference,k.difference,
      scan_append,scan_append,← Path.cover_perm A h.perm]
    ring
  · intro I hi x hx
    rcases List.mem_append.mp hi with hi|hi
    · exact List.mem_append_left _ (h.interior I hi hx)
    exact List.mem_append_right _ (k.interior I hi hx)

theorem extend (l s : List ι) (h : Ledger A (P ∪ cover A l) u v a) :
    Ledger A P (l ++ u ++ s) (l ++ v ++ s) a := by
  simpa using (Ledger.idle.append h).append (Ledger.idle (u := s))

end Ledger

/-- The transport-bound part of a calibration is independent of the
table, the installed phase and the target order inside a tile. -/
def Usable (A : ι → Finset α) (D : ι → ι → ℝ) (d : ℝ) (K : ℕ)
    (a : List (Instruction α ι)) :=
  ∀ I ∈ a, I.Valid A D d ∧ I.passes ≤ K

variable {D : ι → ι → ℝ} {d : ℝ} {K : ℕ}

theorem Usable.append (h : Usable A D d K a) (h' : Usable A D d K b) :
    Usable A D d K (a ++ b) :=
  fun I hI => (List.mem_append.mp hI).elim (h I) (h' I)

def bill (A : ι → Finset α) (f : Finset α → ℝ) (a : List (Instruction α ι)) :=
  (a.map fun I => I.target A f).sum

def measuredBill (A : ι → Finset α) (f : Finset α → ℝ)
    (t : Instruction α ι → ℝ) (a : List (Instruction α ι)) :=
  (a.map fun I => I.cost A f (t I)).sum

theorem bill_append (A : ι → Finset α) (f : Finset α → ℝ)
    (a b : List (Instruction α ι)) :
    bill A f (a ++ b) = bill A f a + bill A f b := by
  rw [bill,List.map_append,List.sum_append]
  rfl

theorem bill_le {f : Finset α → ℝ} {t : Instruction α ι → ℝ}
    (h : ∀ I ∈ a, I.cost A f (t I) ≤ I.target A f) :
    measuredBill A f t a ≤ bill A f a := by
  induction a with
  | nil => exact le_rfl
  | cons I a ih =>
    have hc := h I List.mem_cons_self
    have ht := ih (fun J hJ => h J (List.mem_cons_of_mem _ hJ))
    simp only [measuredBill,bill,List.map_cons,List.sum_cons] at ht ⊢
    exact add_le_add hc ht

end
end SFM.BaseField
