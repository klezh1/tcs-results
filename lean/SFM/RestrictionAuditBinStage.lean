module

public import SFM.RestrictionAuditBinStock
public import SFM.PriceTransportInstall

/-!
# Installed records give a projected sampler in the public catalogue

The ground type may differ across bins, for example because each bin
is indexed by its own finite subtype. Taking the union over the public
family retains a common output type for the subsequent mixture.
-/

@[expose] public section
namespace SFM.RestrictionAudit.MarkStock
open Finset MeasuredSample MeasuredSample.Mesh PriceTransport
open scoped Classical
noncomputable section

variable {α ι I β δ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    [LinearOrder β] [LinearOrder δ] [Fintype I] {h : History α}
    (E : Finset (ι ↪ β)) (T : Finset (Option ι ↪ δ)) (K L R k J : ℕ)

def projected (α I : Type) [Fintype α] [DecidableEq α] [Fintype I] : Finset (MarkAtom α I) :=
  project (bin E T K (Calib.stock (Option ι) L R k) L J α) I

theorem projected_mem {p : Bin α ι β δ} {a : Bin.Records ι}
    (he : p.source ∈ E) (ht : p.target ∈ T) (hk : ∀ i, p.key i ≤ K)
    (ha : p.Stocked L R k h a) (r : ι → Option I) :
    (p.total a L J, Marks.project r (p.draw a L J)) ∈ projected E T K L R k J α I :=
  project_mem _ (bin_mem E T K (Calib.stock (Option ι) L R k) L J
    he ht hk (fun d hd => (ha.1 d hd).2)) r

section Family
variable {X : Type} [Fintype X] (U : X → Type) [∀ x, Fintype (U x)] [∀ x, DecidableEq (U x)]
    (source : ∀ x, Finset (U x ↪ β)) (target : ∀ x, Finset (Option (U x) ↪ δ))

def family (α I : Type) [Fintype α] [DecidableEq α] [Fintype I] : Finset (MarkAtom α I) :=
  univ.biUnion fun x => projected (source x) (target x) K L R k J α I

theorem family_mem {x : X} {p : Bin α (U x) β δ} {a : Bin.Records (U x)}
    (he : p.source ∈ source x) (ht : p.target ∈ target x) (hk : ∀ i, p.key i ≤ K)
    (ha : p.Stocked L R k h a) (r : U x → Option I) :
    (p.total a L J, Marks.project r (p.draw a L J)) ∈ family K L R k J U source target α I :=
  mem_biUnion.mpr ⟨x,mem_univ _,projected_mem _ _ K L R k J he ht hk ha r⟩

end Family

end
end SFM.RestrictionAudit.MarkStock
