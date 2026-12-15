module

public import SFM.MeasuredSampleAtlasTests
public import SFM.RestrictionAuditSetupRepresentative

/-!
# A finite public code for saving and recovering a whole bank

Keep only its permitted address sets and the correctness test. One
representative suffices for each such description. Every future use of
the bank needs only these two certificates. The code has zero scalar
cost since it is never compared with a competing installation.
-/

@[expose] public section
namespace SFM.PriceTransport.Model

open Finset MeasuredSample MeasuredSample.Mesh.Bin RestrictionAudit
open scoped Classical
noncomputable section

variable {α β γ ι Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder γ]
    (A : Model α β γ ι Z) {N m L J R k q b H : ℕ} {h : History β} {δ C : ℝ}

def bankStock (β : Type) [Fintype β] (L R k H : ℕ) :=
  Setup.stock (Setup.bank L R k H β) {fun _ => 0}

def bankImage (N L R k H : ℕ) := Setup.image (A.Banked N L R k)
  (A.Accurate N L) (fun _ _ => 0) (bankStock β L R k H)

def bankTrial (N L R k H q b : ℕ) (δ : ℝ) (h : History β) :=
  Setup.sampler h.toFinset q b δ (A.bankImage N L R k H)

theorem bankImage_sub (N L R k H : ℕ) : A.bankImage N L R k H ⊆ bankStock β L R k H :=
  filter_subset _ _

theorem bank_valid (u : Rate ι m L J C) (hR : 16 ≤ R) (hk : (L : ℝ)*C ≤ k)
    (hH : Fintype.card ι ≤ H)
    (hq : A.namesCharge N (maxSetup L R k (Rows.cardinal Z)) ≤ q)
    (hb : A.namesCharge N (maxSetupBits m L R k (Rows.cardinal Z)) ≤ b)
    (hd : A.namesCharge N (Rows.cardinal Z) * (m : ℝ)^(-C) ≤ δ) :
    Setup.Valid h q b δ (A.bankImage N L R k H) (A.bankTrial N L R k H q b δ h) := by
  obtain ⟨v,ht,ha⟩ := A.installBank (N := N) (h := h) u hR hk
  refine Setup.representative (ht.mono hq hb) (fun f hf => (ha f hf).trans hd) ?_
  intro l y hy
  exact Setup.encode_mem (Setup.bank_mem hH hy) (mem_singleton_self _)

def bankRecord (N L R k : ℕ) (s : Setup.Stamp β) :=
  let : Nonempty (A.Bank N) := ⟨fun i x _ => emptyRecord (A.archiveType i x)⟩
  Setup.decode (A.Banked N L R k) (A.Accurate N L) (fun _ _ => 0) s

theorem bankRecord_ok {s : Setup.Stamp β} (hs : Setup.accept (A.bankImage N L R k H) h s) :
    A.Banked N L R k h (A.bankRecord N L R k s) ∧ s.cost = (fun _ => 0) ∧
      ∀ f, A.Accurate N L f (A.bankRecord N L R k s) = Setup.hit f s := by
  let : Nonempty (A.Bank N) := ⟨fun i x _ => emptyRecord (A.archiveType i x)⟩
  obtain ⟨he,hc,ht⟩ := Setup.transfer (E := A.Banked N L R k) (P := A.Accurate N L)
    (c := fun _ _ => 0) hs
  exact ⟨he,hc.symm,ht⟩

def bankTrials (β : Type) [Fintype β] [DecidableEq β] (L R k H q b : ℕ) (δ : ℝ) :=
  univ.image fun x : Finset (Finset β) × ↥(bankStock β L R k H).powerset =>
    Setup.sampler x.1 q b δ x.2.val

theorem bankTrial_in :
    A.bankTrial N L R k H q b δ h ∈ bankTrials β L R k H q b δ :=
  mem_image.mpr ⟨(h.toFinset,⟨_,mem_powerset.mpr (A.bankImage_sub N L R k H)⟩),mem_univ _,rfl⟩

end
end SFM.PriceTransport.Model
