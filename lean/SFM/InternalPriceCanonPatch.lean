module

public import SFM.InternalPriceSortPatch
public import SFM.BaseFieldExteriorSort
public import SFM.InternalPriceInstallSize

/-!
# Coverage by old comparisons and a sparse set of new comparisons

We retain a full old comparison only when the whole consecutive block
avoids every mark. This permits placing a mark at each discontinuity,
even when a discontinuity changes the labels of an entire suffix.
-/

@[expose] public section
namespace SFM.Sparse.Canon
open Finset BaseField BaseField.Slots BaseField.Scene Repair Interleave InternalPrice
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {Y Z : Type} [Fintype Y] [Fintype Z]
    {n N l : ℕ} {a b u h C : ℝ} (K : Canon s Y Z n N l a b u h C)
    {K' : Canon s Y Z n N l a b u h C} (χ : Finset (Fin l)) [Nonempty Z] [Nonempty Y]

def patch :=
  (patchAt K.witness χ ∅ (Nat.clog 2 K.chunks.length) K.chunks ++
    (K.design.collection ++ K.design.crossing)).map Instruction.anchor

theorem patch_sublist : (K.patch χ).Sublist K.design.acts := by
  rw [patch,Design.acts,Design.initial,K.sorting,← K.chunks_length]
  exact ((patchAt_sublist _ _ _ _ _).append (List.Sublist.refl _)).map _

omit [Nonempty Y] in
theorem patchAt_cover
    (he : ∀ L : List (Fin l), (∃ x y, List.finRange l = x ++ L ++ y) →
      (∀ i ∈ L, i ∉ χ) → K.Exterior K' L)
    (d : ℕ) (r : List (List (Fin l))) {P : Finset (Fin l)}
    (hs : K.scene.Segment P r.flatten) (ho : K.scene.Ordered r.flatten)
    (hs' : K'.scene.Segment P r.flatten) (ho' : K'.scene.Ordered r.flatten)
    (ha : ∃ x y, List.finRange l = x ++ r.flatten ++ y) :
    sortAt K.witness P d r ⊆ patchAt K.witness χ P d r ++ sortAt K'.witness P d r := by
  induction d generalizing r P with
  | zero =>
    rw [patchAt]
    by_cases hz : touches χ r.flatten = 0
    · rw [ite_eq_left hz,List.nil_append]
      rw [(he _ ha (touches_none χ hz)).sort 0 hs ho hs' ho']
    · rw [ite_eq_right hz]
      exact List.subset_append_left _ _
  | succ d ih =>
    by_cases hz : touches χ r.flatten = 0
    · rw [patchAt,ite_eq_left hz,List.nil_append]
      rw [(he _ ha (touches_none χ hz)).sort (d+1) hs ho hs' ho']
    have hn : r ≠ [] := by rintro rfl; exact hz rfl
    let L := r.take (2^d)
    let M := r.drop (2^d)
    have hr : r.flatten = L.flatten ++ M.flatten := by
      rw [← List.flatten_append,List.take_append_drop]
    rw [hr] at hs hs' ho ho' ha
    obtain ⟨x,y,hy⟩ := ha
    have hl := ih L hs.split.1 ho.split.1 hs'.split.1 ho'.split.1
      ⟨x, M.flatten ++ y, by rw [hy]; simp [List.append_assoc]⟩
    have hm := ih M hs.split.2.1 ho.split.2.1 hs'.split.2.1 ho'.split.2.1
      ⟨x ++ L.flatten, y, by rw [hy]; simp [List.append_assoc]⟩
    rw [patchAt,ite_eq_right hz,sortAt,ite_eq_right hn,sortAt,ite_eq_right hn]
    intro I hi
    rcases List.mem_append.mp hi with hi|hi
    · rcases List.mem_append.mp hi with hi|hi
      · rcases List.mem_append.mp (hl hi) with hx|hx
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hx))
      · rcases List.mem_append.mp (hm hi) with hx|hx
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hx))
    · exact List.mem_append_left _ (List.mem_append_right _ hi)

theorem patch_cover (hq : K.q = K'.q)
    (he : ∀ L : List (Fin l), (∃ x y, List.finRange l = x ++ L ++ y) →
      (∀ i ∈ L, i ∉ χ) → K.Exterior K' L) :
    K.design.acts ⊆ K.patch χ ++ K'.design.acts := by
  have hs : K.design.sorting ⊆
      patchAt K.witness χ ∅ (Nat.clog 2 K.chunks.length) K.chunks ++ K'.design.sorting := by
    rw [K.sorting,K'.sorting,← K.chunks_length,← K'.chunks_length,← K.chunks_eq hq]
    exact K.patchAt_cover χ he _ _ (by rw [K.chunks_flatten]; exact K.segment)
      (by rw [K.chunks_flatten]; exact K.order)
      (by rw [K.chunks_flatten]; exact K'.segment)
      (by rw [K.chunks_flatten]; exact K'.order) ⟨[],[],by simp [K.chunks_flatten]⟩
  intro I hi
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hi
  rcases List.mem_append.mp hJ with hj|hj
  · rcases List.mem_append.mp (hs hj) with hx|hx
    · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ hx))
    · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ hx))
  · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ hj))

theorem patch_length :
    (K.patch χ).length ≤ Install.work χ.card (Nat.clog 2 l) K.scene.keys.length := by
  have ht := patchAt_length K.witness χ K.stock (Nat.clog 2 K.chunks.length)
    K.chunks (P:=∅) (by rw [K.chunks_flatten]; exact K.segment)
    (by rw [K.chunks_flatten]; exact K.order) K.chunks_constant (Nat.le_pow_clog (by decide) _)
  have hd : K.chunks.length ≤ l := by
    rw [K.chunks_length]
    exact (K.scene.positions_le _).trans_eq List.length_finRange
  have hm := touches_le χ (l:=K.chunks.flatten) (by rw [K.chunks_flatten]; exact List.nodup_finRange _)
  have hs := ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.succ_le_succ (Nat.clog_mono_right 2 hd)) hm))
  rw [patch,List.length_map,List.length_append,List.length_append,Install.work,add_assoc]
  exact Nat.add_le_add hs K.terminal

end
end SFM.Sparse.Canon
