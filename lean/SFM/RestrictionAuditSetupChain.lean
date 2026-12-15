module

public import SFM.RestrictionAuditSetupReport

/-!
# A finite family of two-stage installations

A bank stamp selects a later calibration. Only finitely many first-stage
outputs can be paid. Outside this set the continuation is immaterial,
so its code is replaced by a fixed dummy. The resulting aggregate offer
keeps both stamps and reports the second-stage charge.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Setup.Offer
open Finset MeasuredSample PriceTransport
open scoped Classical
noncomputable section

variable {α X Z : Type}

def dummy (α Z : Type) : Offer α Z :=
  ⟨fun _ _ => False,fun _ _ => 0,fun _ _ => 0⟩

def keep (S : Finset X) (B : X → Offer α Z) (y : X) :=
  if y ∈ S then B y else dummy α Z

theorem keep_eq {S : Finset X} (B : X → Offer α Z) {y : X} (hy : y ∈ S) :
    keep S B y = B y := ite_eq_left hy

def chain (A : Offer α X) (S : Finset X) (B : X → Offer α Z) : Offer α (X × Z) where
  ready l u := A.ready l u.1 ∧ (keep S B u.1).ready l u.2
  charge u := (keep S B u.1).charge u.2
  result f g := A.result f (fun y => (keep S B y).result f (fun z => g (y,z)))

variable {C : Finset (Offer α X)} {D : Finset (Offer α Z)} {S U : Finset X}
    {A : Offer α X} {B : X → Offer α Z}

def choices (C : Finset (Offer α X)) (D : Finset (Offer α Z)) (S : Finset X) :=
  univ.image fun z : ↥C × (↥S → ↥D) =>
    z.1.val.chain S (fun y => if h : y ∈ S then (z.2 ⟨y,h⟩).val else dummy α Z)

def chains (C : Finset (Offer α X)) (U : Finset X) (D : Finset (Offer α Z)) :=
  U.powerset.biUnion (choices C D)

theorem chain_mem (ha : A ∈ C) (hs : S ⊆ U) (hb : ∀ y ∈ S, B y ∈ D) :
    A.chain S B ∈ chains C U D := by
  refine mem_biUnion.mpr ⟨S,mem_powerset.mpr hs,?_⟩
  let z := fun y : ↥S => (⟨B y.val,hb _ y.property⟩ : ↥D)
  refine mem_image.mpr ⟨(⟨A,ha⟩,z),mem_univ _,?_⟩
  have he : keep S (fun y => if h : y ∈ S then (z ⟨y,h⟩).val else dummy α Z) = keep S B := by
    funext y
    by_cases hy : y ∈ S <;> simp [keep,hy,z]
  dsimp only [chain]
  rw [he]

variable [Fintype α] [DecidableEq α] {h : History α} {q b q' b' : ℕ}

theorem chain_timed (ht : Timed h q b (Ticket A.ready) A.result)
    (hs : ∀ l y, A.ready l y → y ∈ S)
    (hd : ∀ l, h ⊆ l → ∀ y, A.ready l y →
      Timed l q' b' (Ticket (B y).ready) (B y).result) :
    Timed h (q+q') (b+b') (Ticket (A.chain S B).ready) (A.chain S B).result := by
  refine Ticket.post ht (k := fun y f g => (keep S B y).result f fun z => g (y,z)) ?_
  intro l hl y hy
  have hmem := hs l y (Ticket.get hy)
  rw [keep_eq B hmem]
  refine Ticket.map (hd l hl y (Ticket.get hy)) (fun z => (y,z)) ?_
  intro t htt z hz
  exact ⟨hy t htt,by change (keep S B y).ready t z; rw [keep_eq B hmem]; exact hz⟩

omit [Fintype α] [DecidableEq α] in
theorem chain_ready {u : X × Z} (hs : ∀ l y, A.ready l y → y ∈ S)
    (hu : (A.chain S B).ready h u) :
    A.ready h u.1 ∧ (B u.1).ready h u.2 ∧ (A.chain S B).charge u = (B u.1).charge u.2 := by
  have he := keep_eq B (hs h _ hu.1)
  exact ⟨hu.1,by rw [← he]; exact hu.2, congrArg (fun p : Offer α Z => p.charge u.2) he⟩

end
end SFM.RestrictionAudit.Setup.Offer
