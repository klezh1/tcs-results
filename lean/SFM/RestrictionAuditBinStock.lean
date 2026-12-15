module

public import SFM.RestrictionAuditBins

/-!
# Catalogue of complete plain-bin draws

Each occupied group uses one stored affine form. The draw is insensitive
to forms at unoccupied labels. The strict-count correction is another
finite choice from the same normalized-bin data.
-/

@[expose] public section
namespace SFM.RestrictionAudit.MarkStock
open Finset MeasuredSample MeasuredSample.Mesh
open scoped Classical
noncomputable section

variable {α ι β δ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
  [LinearOrder β] [LinearOrder δ] (E : Finset (ι ↪ β)) (T : Finset (Option ι ↪ δ))
  (K : ℕ) (A : Finset (Record (Option ι))) (L J : ℕ)

def layers (α : Type) [Fintype α] [DecidableEq α] : Finset (MarkAtom α ι) :=
  univ.image fun z : Small E T K α × Fin (K+1) × ↥A =>
    (z.1.val.weight z.2.1.val z.2.2.val L J, z.1.val.layer z.2.1.val z.2.2.val L J)

def bin (α : Type) [Fintype α] [DecidableEq α] : Finset (MarkAtom α ι) :=
  let rows := mix (layers E T K A L J α) (Fintype.card ι)
  univ.image fun z : ↥rows × Small E T K α =>
    (fun f => z.1.val.1 f + z.2.val.strictWeight f,
      MeasuredSample.Mesh.join z.1.val.1 z.2.val.strictWeight z.1.val.2 z.2.val.strict)

theorem bin_mem {p : Bin α ι β δ} {a : Bin.Records ι}
    (he : p.source ∈ E) (ht : p.target ∈ T) (hk : ∀ i, p.key i ≤ K)
    (ha : ∀ d ∈ occupied p.key, a d ∈ A) :
    (p.total a L J, p.draw a L J) ∈ bin E T K A L J α := by
  let z : Small E T K α := ⟨p,he,ht,hk⟩
  have hr : (p.rowsWeight a L J,p.rows a L J) ∈ mix (layers E T K A L J α) (Fintype.card ι) := by
    refine mix_mem _ _ (S := occupied p.key) (M := fun d => p.weight d (a d) L J)
      (v := fun d => p.layer d (a d) L J) (card_image_le.trans (le_of_eq card_univ)) ?_
    intro d hd
    have hA := ha d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact mem_image.mpr ⟨(z,⟨p.key i,Nat.lt_succ_of_le (hk i)⟩,⟨a (p.key i),hA⟩),mem_univ _,rfl⟩
  exact mem_image.mpr ⟨(⟨(p.rowsWeight a L J,p.rows a L J),hr⟩,z),mem_univ _,rfl⟩

end
end SFM.RestrictionAudit.MarkStock
