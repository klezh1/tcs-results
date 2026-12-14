module

public import JRP.Upper.Labels
public import JRP.Upper.Paths

/-!
# Release depths and legal service dates

The first positive depth fixes a side of the median path. The selected
endpoint at every later depth lies between the median and a positive
date in the first sibling. Rows without a positive entry use the leaf
depth, where both endpoints coincide with the median.
-/

@[expose] public section

namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {A : Finset ι} {x : Table ι} {m : ι → ℕ}

private theorem release_times (h : ℕ) (v : Table ι) :
    ∃ b : ι → ℕ, ∀ i, (b i = h ∨ 0 < v (b i) i) ∧ (∀ d, 0 < v d i → b i ≤ d) := by
  have hex (i : ι) : ∃ d, d = h ∨ 0 < v d i := ⟨h, Or.inl rfl⟩
  exact ⟨fun i => Nat.find (hex i), fun i => ⟨Nat.find_spec (hex i),
    fun _ hd => Nat.find_min' (hex i) (Or.inr hd)⟩⟩

private theorem path_singleton {h e : ℕ} (he : h ≤ e) (t : ℕ) :
    cell h e (idx h e t) = {t} := by
  simp [cell, idx, left, width, Nat.sub_eq_zero_of_le he]

private theorem path_nested {h d e : ℕ} (hde : d ≤ e) (t : ℕ) :
    cell h e (idx h e t) ⊆ cell h d (idx h d t) := by
  rcases le_total e h with he | he
  · exact cell_nested hde he t
  · rw [path_singleton he, singleton_subset_iff]
    exact cell_idx h d t

private theorem endpoint {h e : ℕ} {i : ι} {side : ι → Bool} :
    recover h m side e i ∈ cell h (e+1) (idx h (e+1) (m i)) ∧
      (side i = true → m i ≤ recover h m side e i) ∧
      (side i = false → recover h m side e i ≤ m i) := by
  obtain ⟨hl, hr⟩ := cell_mem.mp (cell_idx h (e+1) (m i))
  cases hb : side i <;> simp [recover, dest, label, hb, left_mem, right_mem, hl, hr]

private theorem legal_after {h K d e L U : ℕ} {i : ι} {side : ι → Bool}
    (hp : OnPath h K x m i)
    (hs : ∀ t < 2^h, 0 < x t i → L ≤ t ∧ t ≤ U)
    (ha : d = h ∨ 0 < depthX h K x m d i)
    (hside : side i = true ↔ goRight h d (m i)) (hde : d ≤ e) :
    recover h m side e i < 2^h ∧
      L ≤ recover h m side e i ∧ recover h m side e i ≤ U := by
  have hm := hs (m i) hp.1 hp.2.1
  obtain ⟨ht, hge, hle⟩ := endpoint (h := h) (m := m) (side := side) (e := e) (i := i)
  by_cases hd : d < h
  · have he := ha.resolve_left hd.ne
    rw [depthX, ite_eq_left hd.le] at he
    unfold traced at he
    obtain ⟨⟨u, hu, hpu⟩, v, hv, hpv⟩ := emit_children hd he
    have hsub := cell_sub hd.le (idx_lt hd.le hp.1)
    have hbound := mem_range.mp (hsub (path_nested (by omega) (m i) ht))
    rw [cell_union hd] at hsub
    have hnext := path_nested (Nat.succ_le_succ hde) (m i) ht
    have hsep : right h (d+1) (2*idx h d (m i)) ≤ left h (d+1) (2*idx h d (m i)+1) :=
      (Nat.le_succ _).trans_eq (left_child_end h d (idx h d (m i)))
    refine ⟨hbound, ?_⟩
    rcases idx_child hd (m i) with hleft | hright
    · -- The continuing child is on the left. Use its right endpoint.
      have hvb := mem_range.mp (hsub (mem_union_right _ hv))
      have hvp : 0 < x v i := by unfold times scale at hpv; omega
      have hhi := (hs v hvb hvp).2
      rw [hleft] at hnext
      have htr := (cell_mem.mp hnext).2
      have hvl := (cell_mem.mp hv).1
      exact ⟨hm.1.trans (hge (hside.mpr ⟨hd, hleft⟩)), htr.trans (hsep.trans (hvl.trans hhi))⟩
    · -- The continuing child is on the right. Use its left endpoint.
      have hub := mem_range.mp (hsub (mem_union_left _ hu))
      have hup : 0 < x u i := by unfold times scale at hpu; omega
      have hlo := (hs u hub hup).1
      rw [hright] at hnext
      have htl := (cell_mem.mp hnext).1
      have hur := (cell_mem.mp hu).2
      have hfalse : side i = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        have hleft := (hside.mp ht).2
        omega
      exact ⟨hlo.trans (hur.trans (hsep.trans htl)), (hle hfalse).trans hm.2⟩
  · rw [path_singleton (show h ≤ e+1 by omega), mem_singleton] at ht
    rw [ht]
    exact ⟨hp.1, hm⟩

theorem full_release {lo hi : ι → ℕ} {h K : ℕ}
    (hp : ∀ i ∈ A, OnPath h K x m i)
    (hs : ∀ i ∈ A, ∀ t < 2^h, 0 < x t i → lo i ≤ t ∧ t ≤ hi i) :
    ∃ (side : ι → Bool) (b : ι → ℕ), ∀ i ∈ A,
      (∀ d, 0 < depthX h K x m d i → b i ≤ d) ∧
      (∀ d, b i ≤ d → recover h m side d i < 2^h ∧
             lo i ≤ recover h m side d i ∧ recover h m side d i ≤ hi i) := by
  obtain ⟨b, hb⟩ := release_times h (depthX h K x m)
  let side := fun i => decide (goRight h (b i) (m i))
  refine ⟨side, b, ?_⟩
  intro i hi
  exact ⟨(hb i).2, fun _ hd =>
    legal_after (hp i hi) (hs i hi) (hb i).1 (by simp [side]) hd⟩

theorem light_release {lo : ι → ℕ} {h K : ℕ}
    (hp : ∀ i ∈ A, OnPath h K x m i)
    (hs : ∀ i ∈ A, ∀ t < 2^h, 0 < x t i → lo i ≤ t) :
    ∃ b : ι → ℕ, ∀ i ∈ A,
      (∀ d, 0 < lightX h K x m d i → b i ≤ d) ∧
      (∀ d, b i ≤ d → recover h m (fun _ => false) d i < 2^h ∧
             lo i ≤ recover h m (fun _ => false) d i) := by
  obtain ⟨b, hb⟩ := release_times h (lightX h K x m)
  refine ⟨b, ?_⟩
  intro i hi
  have hleft : ¬goRight h (b i) (m i) := by
    intro hr
    have hv := (hb i).1.resolve_left hr.1.ne
    simp [lightX, mask, hr] at hv
  have ha : b i = h ∨ 0 < depthX h K x m (b i) i := by
    simpa [lightX, mask, hleft] using (hb i).1
  have hs' : ∀ t < 2^h, 0 < x t i → lo i ≤ t ∧ t ≤ 2^h :=
    fun t ht hx => ⟨hs i hi t ht hx, ht.le⟩
  refine ⟨(hb i).2, ?_⟩
  intro d hd
  have hlegal := legal_after (side := fun _ => false) (hp i hi) hs' ha (by simp [hleft]) hd
  exact ⟨hlegal.1, hlegal.2.1⟩

end
end JRP.Upper
