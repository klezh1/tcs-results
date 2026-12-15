module

public import SFM.RestrictionAuditBinScore
public import SFM.RestrictionAuditTieStage
public import SFM.RestrictionAuditMeshStock

/-!
# Combining the two parts of a scalar measurement

On each level the main draw uses the plain bins. The second part
corrects the changed priority inside exact ties. Both mixture lengths
are bounded by the number of live labels. The common list of possible
marks does not use any posterior or any real score.
-/

@[expose] public section
namespace SFM.RestrictionAudit.MarkStock
open Finset MeasuredSample PriceTransport Repair.Phases Repair.Phases.Scores
open scoped Classical
noncomputable section

variable {α β γ δ ι Z : Type}

def plus (C D : Finset (MarkAtom β ι)) : Finset (MarkAtom β ι) :=
  univ.image fun z : ↥C × ↥D =>
    (fun f => z.1.val.1 f + z.2.val.1 f,
      MeasuredSample.Mesh.join z.1.val.1 z.2.val.1 z.1.val.2 z.2.val.2)

theorem plus_mem {C D : Finset (MarkAtom β ι)} {B T : Table β → ℝ}
    {v w : Goal β (Bucket.Mark ι)} (hc : (B,v) ∈ C) (hd : (T,w) ∈ D) :
    (fun f => B f + T f, MeasuredSample.Mesh.join B T v w) ∈ plus C D :=
  mem_image.mpr ⟨(⟨(B,v),hc⟩,⟨(T,w),hd⟩),mem_univ _,rfl⟩

variable [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι]
    [LinearOrder γ] [LinearOrder δ]
    (E : Finset (α ↪ γ)) (P K L R k J : ℕ)

def level (β ι : Type) [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (targets : ∀ m, Option (Fin m) ↪ δ) : Finset (MarkAtom β ι) :=
  plus (mix (scores (Orders.restrict E ι) P K L R k J β targets) (Fintype.card ι))
    (mix (tie β ι E (Orders.sort E K)) (Fintype.card ι))

theorem level_mem (targets : ∀ m, Option (Fin m) ↪ δ) {e : α ↪ γ} (he : e ∈ E) (g : α → α)
    (s : Scores α (Signs Z)) (θ : ℝ) (proj : Finset α → Finset β)
    (τ : Scores ι (Signs Z)) (o : α → Option ι) (r : ι → Option ι)
    (hK : Fintype.card (Signs Z × Fin (2 * τ.K)) ≤ K)
    {S : Finset ℕ} (hs : S.card ≤ Fintype.card ι)
    {M : ℕ → Table β → ℝ} {v : ℕ → Goal β (Bucket.Mark ι)}
    (hb : ∀ b ∈ S, (M b,v b) ∈ scores (Orders.restrict E ι) P K L R k J β targets) :
    let T := Repair.Tie.capAt e g s θ proj τ.pos
    let w := Repair.Tie.correction e g s θ proj τ o r
    (fun f => Marks.total S M f + T f, MeasuredSample.Mesh.join (Marks.total S M) T
      (Marks.mix S M v) w) ∈ level E P K L R k J β ι targets :=
  plus_mem (mix_mem _ _ hs hb) (stage_mem E K he g s θ proj τ o r hK)

end
end SFM.RestrictionAudit.MarkStock
