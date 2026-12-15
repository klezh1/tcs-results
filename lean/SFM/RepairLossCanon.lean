module

public import SFM.RepairLossCharge
public import SFM.InternalPriceCanonPatch
public import SFM.RepairPort

/-!
# Physical addresses of common and fresh deterministic readings

A stored row pays all prefixes of the stable sort within each tie.
A later row pays only the missing prefixes of those sorts and the
single global sort. The common data need only apply on contiguous
unmarked intervals, exactly as for the comparison schedule.
-/

@[expose] public section
namespace SFM.Sparse.Canon
open Finset BaseField BaseField.Slots BaseField.Scene Repair Interleave FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {Y Z : Type} [Fintype Y] [Fintype Z]
    {n N l : ℕ} {a b u h C : ℝ} (K : Canon s Y Z n N l a b u h C)
    {α ι : Type} [DecidableEq α] (L : Port (Fin l) α ι)
    (proj : Finset α → Addr n)

def records := K.scene.localCuts ∅ K.chunks

def deposit := K.records.image (proj ∘ L.side)

def release (saved : Finset (Finset (Fin l))) :=
  (K.scene.proxyCuts ∅ (List.finRange l) \ saved).image (proj ∘ L.side)

def withdraw (K' : Canon s Y Z n N l a b u h C) := K.release L proj K'.records

theorem clumps_eq : K.scene.clumps (List.finRange l) = K.chunks := by
  have ho : K.scene.Ordered (List.finRange l) := K.order
  rw [clumps,dite_eq_left ho]
  rfl

theorem deposit_card : (K.deposit L proj).card ≤
    K.scene.positions (List.finRange l) * (K.scene.keys.length + 1) := by
  rw [deposit,← K.chunks_length]
  exact card_image_le.trans (K.scene.localCuts_card _ _)

theorem release_covered (saved : Finset (Finset (Fin l))) :
    (K.scene.proxyCuts ∅ (List.finRange l)).image (proj ∘ L.side) ⊆
      K.release L proj saved ∪ saved.image (proj ∘ L.side) := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  rcases em (t ∈ saved) with h | h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  · exact mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨ht,h⟩))

variable {K' : Canon s Y Z n N l a b u h C} (χ : Finset (Fin l))

private theorem cut_difference {β : Type} [DecidableEq β] (X Y U V : Finset β) :
    ((X ∪ Y) \ (U ∪ V)).card ≤ (X \ U).card + (Y \ V).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro b hb
  obtain ⟨h,h'⟩ := mem_sdiff.mp hb
  rcases mem_union.mp h with h | h
  · exact mem_union_left _ (mem_sdiff.mpr ⟨h,fun hu => h' (mem_union_left _ hu)⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨h,fun hv => h' (mem_union_right _ hv)⟩)

theorem local_difference (he : ∀ M : List (Fin l),
    (∃ x y, List.finRange l = x ++ M ++ y) → (∀ i ∈ M, i ∉ χ) → K.Common K' M)
    (P : Finset (Fin l)) (r : List (List (Fin l)))
    (hi : ∃ x y, List.finRange l = x ++ r.flatten ++ y) :
    (K.scene.localCuts P r \ K'.scene.localCuts P r).card ≤
      touches χ r.flatten * (K.scene.keys.length + 1) := by
  induction r generalizing P with
  | nil => simp [localCuts]
  | cons v r ih =>
    rw [List.flatten_cons] at hi ⊢
    obtain ⟨x,y,hxy⟩ := hi
    have hv : (K.scene.cuts P v \ K'.scene.cuts P v).card ≤
        touches χ v * (K.scene.keys.length + 1) := by
      by_cases hz : touches χ v = 0
      · have hm := he v ⟨x,r.flatten ++ y,by rw [hxy]; simp [List.append_assoc]⟩
          (touches_none χ hz)
        rw [K.scene.cuts_eq P v K'.scene (fun _ _ => rfl) (fun i hi j hj =>
          not_lt.symm.trans ((not_congr (hm.masks.compare j hj i hi)).trans not_lt))]
        simp
      · exact (card_le_card sdiff_subset).trans ((K.scene.cuts_card P v).trans
          (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hz)))
    have ht := ih (P ∪ cover K.scene.atom v)
      ⟨x ++ v,y,by rw [hxy]; simp [List.append_assoc]⟩
    rw [localCuts,localCuts,touches_append,Nat.add_mul]
    exact (cut_difference _ _ _ _).trans (Nat.add_le_add hv ht)

theorem withdraw_card (hq : K.q = K'.q) (he : ∀ M : List (Fin l),
    (∃ x y, List.finRange l = x ++ M ++ y) → (∀ i ∈ M, i ∉ χ) → K.Common K' M) :
    (K.withdraw L proj K').card ≤ (χ.card + 1) * (K.scene.keys.length + 1) := by
  have hh := K.local_difference χ he ∅ K.chunks
    ⟨[],[],by simp [K.chunks_flatten]⟩
  rw [K.chunks_flatten] at hh
  refine card_image_le.trans ?_
  rw [proxyCuts,K.clumps_eq,records,← K.chunks_eq hq,Nat.add_mul,one_mul,
    Nat.add_comm (_ * _),← empty_union (K'.scene.localCuts ∅ K.chunks)]
  exact (cut_difference _ _ _ _).trans (Nat.add_le_add
    ((card_le_card sdiff_subset).trans (K.scene.cuts_card _ _))
    (hh.trans (Nat.mul_le_mul_right _ (touches_le χ (List.nodup_finRange _)))))

end
end SFM.Sparse.Canon
