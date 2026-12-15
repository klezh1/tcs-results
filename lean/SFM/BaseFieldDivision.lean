module

public import SFM.BaseFieldContactAt
public import SFM.BaseFieldAssembly
public import SFM.InternalPricePrimaryRecord

/-!
# Disjoint families of physical angular probes

The indices record a direction, one of two disjoint parities, the
dyadic separation, and which of the two pressure estimates applies.
Only occupied families have clocks and launch settings.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design.Division
open BaseField.Windows FilterMesh
open scoped Classical
noncomputable section

abbrev Mark (n : ℕ) := ContactIndex n × Bool

abbrev Tag (V : Type) [Fintype V] (n d : ℕ) :=
  Direction (Fintype.card V) d × Fin 2 × Mark n

variable {V : Type} [Fintype V] {n d : ℕ} (m : Window V d → Option (Mark n))

def key (w : Window V d) (t : Mark n) : Tag V n d :=
  (w.1, ⟨(w.2.val % 2).toNat, by omega⟩, t)

def raw (w : Window V d) := (m w).map (key w)

abbrev Active := {i : Tag V n d // ∃ w, raw m w = some i}

def classify (w : Window V d) : Option (Active m) :=
  match e : raw m w with
  | none => none
  | some i => some ⟨i, w, e⟩

theorem classify_iff (w : Window V d) (i : Active m) :
    classify m w = some i ↔ raw m w = some i.val := by
  unfold classify
  split <;> rename_i he <;> simp [he, Subtype.ext_iff]

theorem skipped (w : Window V d) : classify m w = none ↔ m w = none := by
  have e : classify m w = none ↔ raw m w = none := by
    unfold classify
    split <;> rename_i he <;> simp [he]
  simpa [raw] using e

abbrev Group (i : Active m) := Fiber (classify m) (some i)
variable (i : Active m)

theorem occupied : Nonempty (Group m i) := by
  obtain ⟨w,h⟩ := i.property
  exact ⟨w,(classify_iff m w i).mpr h⟩

theorem spec (u : Group m i) :
    u.val.1 = i.val.1 ∧ (u.val.2.val % 2).toNat = i.val.2.1.val ∧
      m u.val = some i.val.2.2 := by
  have h := (classify_iff m u.val i).mp u.property
  unfold raw at h
  obtain ⟨t,ht,r⟩ := Option.map_eq_some_iff.mp h
  rw [← r]
  exact ⟨rfl,rfl,ht⟩

def cell (u : Group m i) : CellIndex i.val.1 :=
  cast (congrArg CellIndex (spec m i u).1) u.val.2

theorem pack (u : Group m i) : (⟨i.val.1,cell m i u⟩ : Window V d) = u.val := by
  apply Sigma.ext (spec m i u).1.symm
  exact cast_heq (congrArg CellIndex (spec m i u).1) u.val.2

theorem parity : Parity (fun u => (cell m i u).val) := by
  have hc (u : Group m i) : (cell m i u).val = u.val.2.val :=
    congrArg (fun w : Window V d => w.2.val) (pack m i u)
  constructor
  · intro u v h
    apply Subtype.ext
    rw [← pack m i u, ← pack m i v]
    exact congrArg (fun a : CellIndex i.val.1 => (⟨i.val.1,a⟩ : Window V d)) (Subtype.ext h)
  · intro u v
    rw [hc u,hc v]
    have hu := (spec m i u).2.1
    have hv := (spec m i v).2.1
    omega

theorem card : Fintype.card (Active m) ≤
    Fintype.card (Direction (Fintype.card V) d) * (2 * (Fintype.card (ContactIndex n) * 2)) := by
  simpa [Tag, Mark] using
    (Fintype.card_le_of_injective (fun a : Active m => a.val) Subtype.val_injective)

end
end SFM.LiveProgress.Reset.Design.Division
