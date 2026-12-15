module

public import SFM.RepairLossBreak

/-!
# Direct pricing of the coarse rows

Between consecutive marked labels the key order is already correct.
Thus the original scan has a short weighted invoice, too. This branch
pays for the entire priority gain and needs no stored tie prefixes.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport Slots Runs
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [DecidableEq ι] [Fintype B] [DecidableEq B]
    [Fintype Z] (R : Scene α ι B Z) (P : Finset α) (χ : Finset ι) (l : List ι)

def coarseCuts := R.cuts P l ∪ R.localCuts P (breaks χ l)

theorem coarseCuts_card :
    (R.coarseCuts P χ l).card ≤ (2 * touches χ l + 2) * (R.keys.length + 1) := by
  have h := R.localCuts_card P (breaks χ l)
  rw [breaks_length] at h
  apply (card_union_le _ _).trans
  exact (Nat.add_le_add (R.cuts_card P l) h).trans_eq (by ring)

theorem coarse_invoice {d N : ℕ} (hs : R.Segment P l)
    (hd : ∀ f, IsSubmodular f → R.Drop f P l (R.sorted l))
    (hk : ∀ v : List ι, (∃ x y, l = x ++ v ++ y) → (∀ i ∈ v, i ∉ χ) →
      v.Pairwise (fun i j => R.key j ≤ R.key i))
    (hv : Small d N (R.Y ∘ R.label) l) :
    ∃ I : Invoice α (2 * (R.keys.length + (2 * touches χ l + 1) * R.keys.length)) d N,
      (∀ f, IsSubmodular f → R.loss f P l ≤ I.value f ∧ I.value f ≤ 2 * R.residual f P l) ∧
      I.Backed (R.coarseCuts P χ l) := by
  obtain ⟨I,hi,hi'⟩ := R.sorted_invoice P l hv
  have hj := R.local_invoice P (breaks χ l) (d := d) (N := N) (by rwa [breaks_flatten])
  rw [breaks_length] at hj
  obtain ⟨J,hj,hj'⟩ := hj
  rw [two_mul]
  refine ⟨(I.join J.flip).join (I.join J.flip),fun f hf => ?_,
    (Invoice.Backed.join hi' hj'.flip).twice⟩
  have he : (I.join J.flip).value f = R.residual f P l - R.residual f P (R.sorted l) := by
    rw [Invoice.join_value,Invoice.flip_value,hi,hj,breaks_sorted χ R l hk,
        residual,residual,scanWeighted_change _ _ _ _ (fun _ => (R.sorted_perm l).mem_iff),
        sub_eq_add_neg]
    rfl
  rw [Invoice.join_value,he,← two_mul]
  constructor
  · rw [loss]
    exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (hd f hf))
  · exact mul_le_mul_of_nonneg_left (sub_le_self _
      ((hs.perm (R.sorted_perm l)).residual_nn hf)) zero_le_two

end
end SFM.BaseField.Scene

namespace SFM.Sparse.Canon
open Finset BaseField BaseField.Scene Repair FiniteMenu.Catalogue
noncomputable section

variable {s : Budget.Scale} {Y Z : Type} [Fintype Y] [Fintype Z]
    {n N l : ℕ} {a b u h C : ℝ} (K : Canon s Y Z n N l a b u h C)
    {α ι : Type} [DecidableEq α] (L : Port (Fin l) α ι)
    (proj : Finset α → Addr n) (χ : Finset (Fin l))

def coarseReads :=
  (K.scene.coarseCuts ∅ χ (List.finRange l)).image (proj ∘ L.side)

theorem coarseReads_card :
    (K.coarseReads L proj χ).card ≤ (2*χ.card+2)*(K.scene.keys.length+1) :=
  card_image_le.trans ((K.scene.coarseCuts_card _ _ _).trans (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (touches_le χ (List.nodup_finRange _))) _)))

end
end SFM.Sparse.Canon
