module

public import SFM.RepairLossInvoice
public import SFM.InternalPriceSortPatch

/-!
# Charging deterministic comparisons to the marked labels

On a clean tie the absolute priorities may change, but any two labels
are compared in the same way. Hence all the endpoints for that tie
are already in the old family of paid prefixes. The global scan is
always small and needs no such comparison with the stored field.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport Slots Runs
noncomputable section
open scoped Classical

variable {α ι B Z B' Z' : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    [Fintype B'] [DecidableEq B'] [Fintype Z']
    (R : Scene α ι B Z) (S : Scene α ι B' Z') (P : Finset α)

theorem localCuts_card (r : List (List ι)) :
    (R.localCuts P r).card ≤ r.length * (R.keys.length + 1) := by
  induction r generalizing P with
  | nil => simp [localCuts]
  | cons u r ih =>
    rw [localCuts,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact card_union_le _ _ |>.trans (Nat.add_le_add (R.cuts_card P u) (ih _))

theorem proxyCuts_card {l : List ι} (ho : R.Ordered l) :
    (R.proxyCuts P l).card ≤ (1 + R.positions l) * (R.keys.length + 1) := by
  rw [proxyCuts,Nat.add_mul,Nat.one_mul,← (clumps_spec ho).2.1]
  exact card_union_le _ _ |>.trans (Nat.add_le_add (R.cuts_card _ _) (R.localCuts_card _ _))

variable [DecidableEq ι] (χ : Finset ι)

private theorem union_charge {β : Type} [DecidableEq β] (X Y U V : Finset β) :
    ((X ∪ Y) \ (U ∪ V)).card ≤ (X \ U).card + (Y \ V).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro b hb
  obtain ⟨h,h'⟩ := mem_sdiff.mp hb
  rcases mem_union.mp h with h | h
  · exact mem_union_left _ (mem_sdiff.mpr ⟨h,fun hu => h' (mem_union_left _ hu)⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨h,fun hv => h' (mem_union_right _ hv)⟩)

def CleanKeys (l : List ι) :=
  ∀ i ∈ l, i ∉ χ → ∀ j ∈ l, j ∉ χ → R.q (R.label i) = R.q (R.label j) →
    (R.key i ≤ R.key j ↔ S.key i ≤ S.key j)

theorem localCuts_fresh (r : List (List ι)) (ha : R.atom = S.atom)
    (hc : ∀ u ∈ r, constant (R.q ∘ R.label) u) (hk : R.CleanKeys S χ r.flatten) :
    (R.localCuts P r \ S.localCuts P r).card ≤ touches χ r.flatten * (R.keys.length + 1) := by
  induction r generalizing P with
  | nil => simp [localCuts]
  | cons u r ih =>
    have hc' := hc u List.mem_cons_self
    have hu : (R.cuts P u \ S.cuts P u).card ≤ touches χ u * (R.keys.length + 1) := by
      by_cases he : touches χ u = 0
      · have hn := touches_none χ he
        rw [R.cuts_eq P u S (fun _ _ => congrFun ha _) (fun i hi j hj =>
          hk _ (List.mem_append_left _ hi) (hn _ hi)
            _ (List.mem_append_left _ hj) (hn _ hj) (hc'.2 i hi j hj))]
        simp
      · exact (card_le_card sdiff_subset).trans ((R.cuts_card _ _).trans
          (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he)))
    have htail := ih (P ∪ cover R.atom u) (fun v hv => hc v (List.mem_cons_of_mem _ hv))
      (fun i hi hi' j hj hj' => hk i (List.mem_append_right _ hi) hi'
        j (List.mem_append_right _ hj) hj')
    rw [localCuts,localCuts,← ha,List.flatten_cons,touches_append,Nat.add_mul]
    exact (union_charge _ _ _ _).trans (Nat.add_le_add hu htail)

theorem proxyCuts_fresh {l : List ι} (ho : R.Ordered l) (ha : R.atom = S.atom)
    (hk : R.CleanKeys S χ l) :
    (R.proxyCuts P l \ S.localCuts P (R.clumps l)).card ≤
      (1 + touches χ l) * (R.keys.length + 1) := by
  obtain ⟨he,_,hc⟩ := clumps_spec ho
  have h := R.localCuts_fresh S P χ _ ha hc (by rwa [he])
  rw [he] at h
  rw [proxyCuts,Nat.add_mul,one_mul,← empty_union (S.localCuts P (R.clumps l))]
  exact (union_charge _ _ _ _).trans (Nat.add_le_add
    ((card_le_card sdiff_subset).trans (R.cuts_card P l)) h)

end
end SFM.BaseField.Scene
