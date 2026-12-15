module

public import SFM.MeasuredSampleBinDraw
public import SFM.RestrictionAuditMarkStock

/-!
# A finite alphabet of normalized bins

A bin table is forced by its address map. With bounded count labels
and finite choices of priorities, the remaining data are finite maps.
No bound on the number of distinct submodular objectives is used.
-/

@[expose] public section
namespace SFM.RestrictionAudit.MarkStock
open Finset MeasuredSample MeasuredSample.Mesh
open scoped Classical
noncomputable section

variable {α ι β δ : Type} [DecidableEq α] [DecidableEq ι]
  (E : Finset (ι ↪ β)) (T : Finset (Option ι ↪ δ)) (K : ℕ)

abbrev Small (α : Type) [DecidableEq α] := {p : Bin α ι β δ //
  p.source ∈ E ∧ p.target ∈ T ∧ ∀ i, p.key i ≤ K}

theorem bin_ext {p q : Bin α ι β δ} (hl : p.locate = q.locate)
    (he : p.source = q.source) (ht : p.target = q.target)
    (hr : p.rep = q.rep) (hk : p.key = q.key) : p = q := by
  have hv : p.table = q.table := by
    funext f U
    rw [p.price,q.price,hl]
  cases p
  cases q
  rw [Bin.mk.injEq]
  exact ⟨hv,hl,he,ht,hr,hk⟩

variable [Fintype α] [Fintype ι]

def code (z : Small E T K α) :
    (Finset ι → Finset α) × ↥E × ↥T × (ι → Option ι) × (ι → Fin (K+1)) :=
  (z.val.locate,⟨z.val.source,z.property.1⟩,⟨z.val.target,z.property.2.1⟩,z.val.rep,
      fun i => ⟨z.val.key i,Nat.lt_succ_of_le (z.property.2.2 i)⟩)

instance : Fintype (Small E T K α) := by
  apply Fintype.ofInjective (code E T K)
  intro x y h
  simp only [code,Prod.mk.injEq,Subtype.mk.injEq] at h
  obtain ⟨hl,he,ht,hr,hk⟩ := h
  exact Subtype.ext (bin_ext hl he ht hr (funext fun i => congrArg Fin.val (congrFun hk i)))

end
end SFM.RestrictionAudit.MarkStock
