module

public import SFM.MeasuredSampleVisitFailure

/-!
# The fresh and cached first stages

The fresh policy installs the whole bank. A later visit starts from
an already paid record and emits its stamp without an oracle call.
Decoding may choose a different record with the same success test
and payment certificate. Either can be used for subsequent visits.
-/

@[expose] public section
namespace SFM.PriceTransport.Model.Visit

open Finset MeasuredSample RestrictionAudit Repair Repair.Phases.Scores
open MeasuredSample.Mesh.Bin
open scoped Classical
noncomputable section

variable {α β γ ι κ Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [DecidableEq κ] [LinearOrder γ]
    {A : Model α β γ ι Z} {B : Model α β γ κ Z}
    (V : Visit B A)
    {h l : History β} {q b : ℕ} {v : Goal β (Setup.Stamp β)} {f : Table β}
    {e : Setup.Stamp β} {z : Setup.Stamp β × Setup.Stamp β}


def install (h : History β) :=
  B.bankTrial V.N V.L V.R V.k V.H V.bankCalls V.bankBits V.bankError h

def stamp (a : B.Bank V.N) :=
  Setup.encode (B.Banked V.N V.L V.R V.k) (B.Accurate V.N V.L) (fun _ _ => 0) a

def reuse (a : B.Bank V.N) : Goal β (Setup.Stamp β) :=
  fun _ g => g (V.stamp a)

variable {V} {a : B.Bank V.N}

theorem Valid.install_valid (hv : V.Valid) (u : Rate κ V.m V.L V.J V.C)
    (h : History β) :
    Setup.Valid h V.bankCalls V.bankBits V.bankError V.image (V.install h) :=
  B.bank_valid u hv.repetitions hv.median hv.size le_rfl le_rfl le_rfl

theorem Valid.install (hv : V.Valid) (u : Rate κ V.m V.L V.J V.C)
    (hp : V.base ⊆ h.toFinset) :
    V.Primed h V.bankCalls V.bankBits (V.install h) :=
  ⟨hp,(hv.install_valid u h).1⟩

theorem Valid.install_error (hv : V.Valid) (u : Rate κ V.m V.L V.J V.C)
    (hp : V.base ⊆ h.toFinset) (hf : IsSubmodular f) :
    (V.issue (V.install h)).result f (miss (V.passes f)) ≤ V.error + V.bankError :=
  (hv.install u hp).failure hv hf ((hv.install_valid u h).2 f hf)

theorem Stored.code (hs : V.Stored h a) (hv : V.Valid) :
    (Ticket (Setup.accept V.image)).paid h (V.stamp a) :=
  Setup.encode_paid (Setup.encode_mem (Setup.bank_mem hv.size hs.bank) (mem_singleton_self _))
    (fun _ hl => hs.bank.mono hl)

theorem Stored.reuse (hs : V.Stored h a) (hv : V.Valid) :
    V.Primed h 0 0 (V.reuse a) := ⟨hs.physical,Ticket.fixed (hs.code hv)⟩

theorem Stored.reuse_error (hs : V.Stored h a) (hv : V.Valid)
    (hf : IsSubmodular f) (hg : V.Accurate f a) :
    (V.issue (V.reuse a)).result f (miss (V.passes f)) ≤ V.error := by
  have he : Setup.hit f (V.stamp a) := hg
  have h₀ : V.reuse a f (miss (Setup.hit f)) ≤ 0 := by
    simp only [Visit.reuse,miss,ite_eq_left he,le_refl]
  exact ((hs.reuse hv).failure hv hf h₀).trans_eq (add_zero _)

theorem Stored.conditional_error (hs : V.Stored h a) (hv : V.Valid) (hf : IsSubmodular f) :
    (V.issue (V.reuse a)).result f
      (miss (fun z => V.Accurate f a → V.passes f z)) ≤ V.error := by
  by_cases hg : V.Accurate f a
  · simpa only [hg,true_implies] using hs.reuse_error hv hf hg
  have ht := Ticket.expectation ((hs.reuse hv).tickets hv) hf
  have he : miss (fun z => V.Accurate f a → V.passes f z) = fun _ => 0 := by
    funext z
    simp [miss,hg]
  rw [he,ht.const]
  unfold Visit.error risk
  positivity

end
end SFM.PriceTransport.Model.Visit
