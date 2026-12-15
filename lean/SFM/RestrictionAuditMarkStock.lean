module

public import SFM.PriceTransportAbsolute
public import Mathlib.Data.Fintype.Sigma

/-!
# Finite catalogues of signed scalar samplers

A scalar sampler consists of a measured magnitude and a discrete mark
law. A projection changes only the reported label. A bounded mixture
is coded by an arbitrary finite sequence of catalogue entries. In
particular, repetitions keep their full multiplicities.
-/

@[expose] public section
namespace SFM.RestrictionAudit
open Finset MeasuredSample PriceTransport
open scoped Classical
noncomputable section

abbrev MarkAtom (α ι : Type) := (Table α → ℝ) × Goal α (Bucket.Mark ι)

namespace MarkStock

variable {α ι I J : Type} (C : Finset (MarkAtom α ι)) (N : ℕ)

def project [Fintype ι] (I : Type) [Fintype I] : Finset (MarkAtom α I) :=
  univ.image fun z : (ι → Option I) × ↥C =>
    (z.2.val.1, Marks.project z.1 z.2.val.2)

theorem project_mem [Fintype ι] [Fintype I] {M : Table α → ℝ} {v : Goal α (Bucket.Mark ι)}
    (h : (M,v) ∈ C) (r : ι → Option I) :
    (M,Marks.project r v) ∈ project C I :=
  mem_image.mpr ⟨(r,⟨(M,v),h⟩),mem_univ _,rfl⟩

abbrev Sequence := Σ m : Fin (N+1), Fin m.val → ↥C

def mixture (z : Sequence C N) : MarkAtom α ι :=
  let w := fun i => (z.2 i).val.1
  (Marks.total univ w,Marks.mix univ w (fun i => (z.2 i).val.2))

def mix := univ.image (mixture C N)

private theorem reindex {m : ℕ} {S : Finset J} (e : Fin m ≃ ↥S) (a : J → ℝ) :
    ∑ i, a (e i).val = ∑ j ∈ S, a j :=
  (e.sum_comp (fun x => a x.val)).trans (sum_coe_sort S a)

theorem mix_mem {S : Finset J} {M : J → Table α → ℝ} {v : J → Goal α (Bucket.Mark ι)}
    (hs : S.card ≤ N) (h : ∀ j ∈ S, (M j,v j) ∈ C) :
    (Marks.total S M,Marks.mix S M v) ∈ mix C N := by
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let z : Sequence C N := ⟨⟨S.card,Nat.lt_succ_of_le hs⟩, fun i =>
    ⟨(M (e i).val, v (e i).val),h _ (e i).property⟩⟩
  refine mem_image.mpr ⟨z,mem_univ _,Prod.ext ?_ ?_⟩
  · exact funext fun f => reindex e (fun j => M j f)
  · funext f g
    have hm := reindex e (fun j => M j f)
    have hv := reindex e (fun j => M j f * v j f g)
    simp only [mixture,z,Marks.mix,Choice.select,hm,hv]

/-- A common stock for two independently indexed mixtures, such as
the exact-tie correction and the plain-bin sample. -/
def both (T : Finset (MarkAtom α ι)) (m : ℕ) :=
  mix (mix C N ∪ mix T m) 2

theorem both_mem {T : Finset (MarkAtom α ι)} {m : ℕ}
    {M : Bool → Table α → ℝ} {v : Bool → Goal α (Bucket.Mark ι)}
    (hf : (M false,v false) ∈ mix C N) (ht : (M true,v true) ∈ mix T m) :
    (Marks.total univ M,Marks.mix univ M v) ∈ both C N T m :=
  mix_mem _ _ (by simp) (fun j _ => by
    cases j
    · exact mem_union_left _ hf
    · exact mem_union_right _ ht)

end MarkStock

end
end SFM.RestrictionAudit
