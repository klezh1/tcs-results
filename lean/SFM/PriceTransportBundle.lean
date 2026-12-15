module

public import SFM.PriceTransportInstall
public import SFM.MeasuredSampleBinUniform
public import SFM.MeasuredSampleBinBias

/-!
# Installation and sampling on a family of plain bins

Only occupied bins have a physical record. A fresh list of bins may
be any finite subfamily. Calls for setup add across bins, whereas a
single subsequent draw accesses just one selected bin.
-/

@[expose] public section
namespace SFM.PriceTransport.Bundle
open Finset MeasuredSample MeasuredSample.Mesh MeasuredSample.Mesh.Bin
open scoped Classical
noncomputable section

variable {α β δ ι : Type} [Fintype α] [DecidableEq α] [LinearOrder β] [LinearOrder δ]
    {τ : ℕ → Type} [∀ b, Fintype (τ b)] [∀ b, DecidableEq (τ b)]
    {h : History α} {n L R k J P : ℕ} {C : ℝ}
    (S : Finset ℕ) (p : ∀ b, Bin α (τ b) β δ)

abbrev Records (τ : ℕ → Type) := ∀ b, Bin.Records (τ b)

def blank (τ : ℕ → Type) : Bundle.Records τ := fun b _ => emptyRecord (τ b)

def Stored (L R k : ℕ) (h : History α) (a : Bundle.Records τ) :=
  Ticket.collected S (blank τ) (fun b => (p b).Stocked L R k) h a

def Correct (L : ℕ) (f : Table α) (a : Bundle.Records τ) :=
  ∀ b ∈ S, (p b).Correct f (a b) L

variable {p S} (u : ∀ b ∈ S, Rate (τ b) n L J C)
  (hc : ∀ b ∈ S, (occupied (p b).key).card ≤ P)

include u hc in
theorem install (hR : 16 ≤ R) (hk : (L : ℝ) * C ≤ k) :
    ∃ v, Timed h (S.card * maxSetup L R k P)
      (S.card * maxSetupBits n L R k P) (Ticket (Stored S p L R k)) v ∧
      ∀ f, IsSubmodular f → v f (miss (Correct S p L f)) ≤
        S.card * (P * (n : ℝ)^(-C)) := by
  have hx (b) (hb : b ∈ S) :
      ∃ v, Timed h (maxSetup L R k P) (maxSetupBits n L R k P)
        (Ticket ((p b).Stocked L R k)) v ∧
        ∀ f, IsSubmodular f → v f (miss (fun a => (p b).Correct f a L)) ≤
          P * (n : ℝ)^(-C) := by
    obtain ⟨v,ht,ha⟩ := (p b).install (h := h) (u b hb) hR hk
    exact ⟨v,ht.mono ((p b).setup_le (u b hb) R k (hc b hb))
        ((p b).setupBits_le (u b hb) R k (hc b hb)),
      fun f hf => (ha f hf).trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (hc b hb)) (by positivity))⟩
  have ht := Ticket.collect S (blank τ)
    (q := fun _ => maxSetup L R k P) (b := fun _ => maxSetupBits n L R k P)
    (E := fun b => (p b).Stocked L R k) (P := fun b f a => (p b).Correct f a L)
    (ε := fun _ => P * (n : ℝ)^(-C)) hx
  simp only [sum_const,smul_eq_mul,nsmul_eq_mul] at ht
  exact ht

variable (e : ∀ b, τ b ↪ ι) (p S) (a : Bundle.Records τ)

def amount (L J b : ℕ) := (p b).total (a b) L J

def component (L J b : ℕ) :=
  Marks.project (some ∘ e b) ((p b).draw (a b) L J)

def bill (L J : ℕ) := Marks.total S (amount p a L J)
def draw (L J : ℕ) := Marks.mix S (amount p a L J) (component p e a L J)

variable {S p a} {site : ∀ b, τ b → ℕ}
    (hs : Stored S p L R k h a) (hj : ∀ b ∈ S, (p b).Journal h (site b))

include u hs hj

theorem measured : Measured h (bill S p a L J) :=
  Marks.measured fun b hb =>
    (((hs.1 b hb).installed).paid (u b hb) (hj b hb)).measured

theorem nonneg (f : Table α) (hf : IsSubmodular f) : 0 ≤ bill S p a L J f :=
  Marks.nonneg fun b hb =>
    (((hs.1 b hb).installed).paid (u b hb) (hj b hb)).nonneg f hf

include hc

theorem timed :
    Timed h (maxCalls L J) (maxBits n L J P + S.card)
      (discrete α (Bucket.Mark ι)) (Bundle.draw S p e a L J) := by
  refine Marks.timed ?_ ?_ ?_
  · exact fun b hb => ((hs.1 b hb).installed.paid (u b hb) (hj b hb)).measured
  · exact fun f hf b hb => ((hs.1 b hb).installed.paid (u b hb) (hj b hb)).nonneg f hf
  · intro b hb
    exact Marks.timed_project _ (((hs.1 b hb).installed.timed (u b hb) (hj b hb)).mono
      (u b hb).calls_le ((p b).bits_le (u b hb) (hc b hb)))

theorem paid :
    Piece h (maxCalls L J) (bill S p a L J) (Bundle.draw S p e a L J) :=
  ⟨measured u hs hj, nonneg u hs hj, (Bundle.timed u hc e hs hj).compiles⟩

end
end SFM.PriceTransport.Bundle
