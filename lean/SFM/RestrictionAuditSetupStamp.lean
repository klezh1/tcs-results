module

public import SFM.PriceTransportCollect

/-!
# Finite descriptions of phase tickets

The actual phase and the record type are allowed to vary with the
initial geometry. To compile a calibration, remember the sets of
addresses supporting its use, its pointwise correctness predicate,
and the cost used to compare trials. Retain only descriptions with an
actual preimage. The decoder thus always returns a realizable record.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Setup
open Finset MeasuredSample PriceTransport
open scoped Classical
noncomputable section

variable {α Y : Type} [Fintype α] [DecidableEq α]

structure Stamp (α : Type) where
  permits : Finset (Finset (Finset α))
  correct : Table α → Prop
  cost : Table α → ℝ

def stock (A : Finset (Table α → Prop)) (D : Finset (Table α → ℝ)) : Finset (Stamp α) :=
  univ.image fun z : Finset (Finset (Finset α)) × ↥A × ↥D =>
    ⟨z.1,z.2.1.val,z.2.2.val⟩

def accept (S : Finset (Stamp α)) (h : History α) (s : Stamp α) :=
  s ∈ S ∧ h.toFinset ∈ s.permits

def hit (f : Table α) (s : Stamp α) := s.correct f

variable (E : History α → Y → Prop) (P : Table α → Y → Prop) (c : Y → Table α → ℝ)

def encode (y : Y) : Stamp α :=
  ⟨univ.filter (fun u => (Ticket E).paid u.toList y), fun f => P f y, c y⟩

def image (C : Finset (Stamp α)) :=
  C.filter fun s => ∃ y, encode E P c y = s

variable {E P c} {C : Finset (Stamp α)} {h : History α} {y : Y} {s : Stamp α}

omit [Fintype α] in
theorem canonical_list (h : History α) : h ⊆ h.toFinset.toList :=
  fun _ hw => by simpa using hw

omit [Fintype α] in
theorem from_list (h : History α) : h.toFinset.toList ⊆ h :=
  fun _ hw => by simpa using hw

theorem permits_iff : h.toFinset ∈ (encode E P c y).permits ↔ (Ticket E).paid h y := by
  simp only [encode,mem_filter]
  exact ⟨fun hz => Ticket.extend hz.2 (from_list _),fun hz =>
    ⟨mem_univ _, Ticket.extend hz (canonical_list _)⟩⟩

omit [DecidableEq α] in
theorem encode_mem {A : Finset (Table α → Prop)} {D : Finset (Table α → ℝ)}
    (ha : (fun f => P f y) ∈ A) (hd : c y ∈ D) : encode E P c y ∈ stock A D :=
  mem_image.mpr ⟨((encode E P c y).permits,⟨_,ha⟩,⟨_,hd⟩),mem_univ _,rfl⟩

theorem encode_paid (hc : encode E P c y ∈ C) (hy : (Ticket E).paid h y) :
    (Ticket (accept (image E P c C))).paid h (encode E P c y) :=
  fun _ hl => ⟨mem_filter.mpr ⟨hc,y,rfl⟩,permits_iff.mpr (Ticket.extend hy hl)⟩

variable [Nonempty Y]

def decode (E : History α → Y → Prop) (P : Table α → Y → Prop)
    (c : Y → Table α → ℝ) (s : Stamp α) : Y :=
  if h : ∃ y, encode E P c y = s then h.choose else Classical.choice ‹Nonempty Y›

omit [DecidableEq α] in
theorem decode_eq (hs : s ∈ image E P c C) :
    encode E P c (decode E P c s) = s := by
  have hg := (mem_filter.mp hs).2
  rw [decode,dite_eq_left hg]
  exact hg.choose_spec

theorem decode_paid (hs : accept (image E P c C) h s) :
    (Ticket E).paid h (decode (Y := Y) E P c s) :=
  (permits_iff (P := P) (c := c)).mp (by rw [decode_eq hs.1]; exact hs.2)

omit [DecidableEq α] in
theorem decode_correct (hs : s ∈ image E P c C) (f : Table α) :
    P f (decode E P c s) = hit f s :=
  congrArg (hit f) (decode_eq hs)

omit [DecidableEq α] in
theorem decode_cost (hs : s ∈ image E P c C) : c (decode E P c s) = s.cost :=
  congrArg Stamp.cost (decode_eq hs)

end
end SFM.RestrictionAudit.Setup
