module

public import SFM.FoldsMesh

/-!
# A whole window from the scores on a sparse support

Split at one point between the two halves and at the two scores of each
supported label. The exterior may have arbitrarily many scores. They
need to lie on the integration grid but add no runs to the subdivision.
-/

@[expose] public section

namespace SFM.Folds

open Finset Widths

noncomputable section

variable {α : Type*} {q φ : α → ℝ} {R : Finset ℝ} {a ζ c ε : ℝ} {n k : ℕ}

private theorem tick_add (a ζ : ℝ) (i j : ℕ) :
    tick (tick a ζ i) ζ j = tick a ζ (i + j) := by
  unfold tick
  rw [Nat.cast_add]
  ring

theorem Mesh.slice (hm : Mesh R a ζ n) {i m : ℕ} (hi : i + m ≤ n) :
    Mesh R (tick a ζ i) ζ m := by
  refine ⟨hm.pos, ?_, ?_⟩
  · intro j hj
    rw [tick_add]
    exact hm.points _ (by omega)
  · intro j hj
    rw [tick_add, tick_add, ← Nat.add_assoc]
    exact hm.cells _ (by omega)

/-- Every interior breakpoint is itself a grid tick. -/
theorem Mesh.index (hm : Mesh R a ζ n) {i j : ℕ} (hj : j ≤ n) {x : ℝ} (hx : x ∈ R)
    (hi : tick a ζ i < x) (hxj : x < tick a ζ j) :
    ∃ m, i < m ∧ m < j ∧ tick a ζ m = x := by
  have hex : ∃ m, x ≤ tick a ζ m := ⟨j, hxj.le⟩
  let m := Nat.find hex
  have hinc := tick_increasing a hm.pos
  have hval : x ≤ tick a ζ m := Nat.find_spec hex
  have him : i < m := hinc.lt_iff_lt.mp (hi.trans_le hval)
  have hmj : m ≤ j := Nat.find_min' hex hxj.le
  have hprev : tick a ζ (m - 1) < x := lt_of_not_ge
    (Nat.find_min hex (show m - 1 < m by omega))
  have hcur := hm.cells (m - 1) (by omega) x hx hprev
  rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at hcur
  exact ⟨m, him, hinc.lt_iff_lt.mp (hcur.trans_lt hxj), hcur.antisymm hval⟩

private def breaks (B : Finset ℝ) (l r : ℝ) : Finset ℝ :=
  B.filter fun y => l < y ∧ y < r

private theorem break_count {B : Finset ℝ} {l x r : ℝ} (hx : x ∈ breaks B l r) :
    (breaks B l x).card + (breaks B x r).card + 1 ≤ (breaks B l r).card := by
  have hd : Disjoint (breaks B l x) (breaks B x r) :=
    disjoint_left.mpr fun _ h h' => (mem_filter.mp h).2.2.not_ge (mem_filter.mp h').2.1.le
  have hn : x ∉ breaks B l x ∪ breaks B x r := by simp [breaks]
  rw [← card_union_of_disjoint hd, ← card_insert_of_notMem hn]
  apply card_le_card
  intro y hy
  obtain ⟨_, hlx, hxr⟩ := mem_filter.mp hx
  rcases mem_insert.mp hy with rfl | h
  · exact hx
  · rcases mem_union.mp h with h | h
    · obtain ⟨hy', hly, hyx⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hy', hly, hyx.trans hxr⟩
    · obtain ⟨hy', hxy, hyr⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hy', hlx.trans hxy, hyr⟩

private theorem partition (hm : Mesh R a ζ n) (hk : 0 < k) (hε : 0 ≤ ε)
    (hacc : 1 ≤ ε * (k : ℝ)) {B : Finset ℝ} (hB : B ⊆ R)
    (hr : ∀ i j, i ≤ j → j ≤ n → breaks B (tick a ζ i) (tick a ζ j) = ∅ →
      Run q φ (tick a ζ i) (tick a ζ j) c)
    (b : ℕ) {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n)
    (hb : (breaks B (tick a ζ i) (tick a ζ j)).card ≤ b) :
    ∃ S, Window R q φ c ε (tick a ζ i) (tick a ζ j) S ∧
      S.length ≤ (b + 1) * (4 * k * (Nat.clog 2 n + 1) + 1) := by
  induction b using Nat.strong_induction_on generalizing i j with
  | _ b ih =>
    rcases (breaks B (tick a ζ i) (tick a ζ j)).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · have hm' := hm.slice (i := i) (m := j - i) (by omega)
      have htile := hm'.subdivide hk hε hacc
      rw [tick_add, Nat.add_sub_of_le hij] at htile
      obtain ⟨S, hS, hs⟩ := htile
      refine ⟨S, .run (hr i j hij hjn h) hS, hs.trans ?_⟩
      apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos b))
      have hlog := Nat.clog_mono_right 2 (show j - i ≤ n by omega)
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog 1)) _
    · obtain ⟨hxB, hix, hxj⟩ := mem_filter.mp hx
      obtain ⟨u, hiu, huj, rfl⟩ := hm.index hjn (hB hxB) hix hxj
      have hcount := (break_count hx).trans hb
      let b₁ := (breaks B (tick a ζ i) (tick a ζ u)).card
      let b₂ := (breaks B (tick a ζ u) (tick a ζ j)).card
      change b₁ + b₂ + 1 ≤ b at hcount
      obtain ⟨S, hS, hs⟩ := ih b₁ (by omega) hiu.le (huj.le.trans hjn) le_rfl
      obtain ⟨T, hT, ht⟩ := ih b₂ (by omega) huj.le hjn le_rfl
      refine ⟨S ++ T, .join hS hT, ?_⟩
      rw [List.length_append]
      apply (Nat.add_le_add hs ht).trans
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)

/-- The point `x` separates two pieces of width at most `2 c` each.
At most two further breakpoints are needed per supported label. -/
theorem Mesh.window (hm : Mesh R a ζ n) (hgrid : Grid R q φ)
    (D : Finset α) (hext : ∀ i ∉ D, φ i = c) (hbound : ∀ i, |φ i| ≤ c)
    {x : ℝ} (hx : x ∈ R) (hl : x - a ≤ 2 * c) (hr : tick a ζ n - x ≤ 2 * c)
    (hk : 0 < k) (hε : 0 ≤ ε) (hacc : 1 ≤ ε * (k : ℝ)) :
    ∃ S, Window R q φ c ε a (tick a ζ n) S ∧
      S.length ≤ (2 * D.card + 2) * (4 * k * (Nat.clog 2 n + 1) + 1) := by
  let A := D.image fun i => q i + φ i
  let B := D.image fun i => q i - φ i
  let C := insert x (A ∪ B)
  have hC : C ⊆ R := by
    intro y hy
    rcases mem_insert.mp hy with rfl | h
    · exact hx
    rcases mem_union.mp h with h | h
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact hgrid.plus i
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact hgrid.minus i
  have hcard : C.card ≤ 2 * D.card + 1 := by
    have hA : A.card ≤ D.card := card_image_le
    have hB : B.card ≤ D.card := card_image_le
    apply (card_insert_le x (A ∪ B)).trans
    have hu := card_union_le A B
    omega
  have hrun (i j : ℕ) (_ : i ≤ j) (hjn : j ≤ n)
      (hempty : breaks C (tick a ζ i) (tick a ζ j) = ∅) :
      Run q φ (tick a ζ i) (tick a ζ j) c := by
    have hout (y : ℝ) (hy : y ∈ C) : y ≤ tick a ζ i ∨ tick a ζ j ≤ y := by
      rcases le_or_gt y (tick a ζ i) with h | h
      · exact .inl h
      · right
        apply le_of_not_gt
        intro hyj
        have hin : y ∈ breaks C (tick a ζ i) (tick a ζ j) := mem_filter.mpr ⟨hy, h, hyj⟩
        rw [hempty] at hin
        exact notMem_empty _ hin
    refine ⟨?_, hbound, ?_⟩
    · have hinc := (tick_increasing a hm.pos).monotone
      rcases hout x (mem_insert_self _ _) with h | h
      · exact (sub_le_sub (hinc hjn) h).trans hr
      · have ha : a ≤ tick a ζ i := by simpa using hinc (Nat.zero_le i)
        exact (sub_le_sub h ha).trans hl
    · intro p
      by_cases hp : p ∈ D
      · exact .inr ⟨hout _ (mem_insert_of_mem (mem_union_left B (mem_image_of_mem _ hp))),
          hout _ (mem_insert_of_mem (mem_union_right A (mem_image_of_mem _ hp)))⟩
      · exact .inl (hext p hp)
  have hb : (breaks C (tick a ζ 0) (tick a ζ n)).card ≤ 2 * D.card + 1 :=
    (card_le_card (filter_subset _ _)).trans hcard
  have h := partition hm hk hε hacc hC hrun _ (Nat.zero_le _) le_rfl hb
  simpa only [tick_zero, Nat.add_assoc] using h

variable [Fintype α] [DecidableEq α] {f : Finset α → ℝ} {g : α → ℝ}

/-- Existence, count and both error budgets for the measured strips of a
whole window, at any retained fold of the original field. -/
theorem measured_window (hf : IsSubmodular f) (he : f ∅ = 0) (hg : IsBase f g)
    (hq : lovasz f q = ∑ i, q i * g i) (r : ℕ) (v φ : ℕ → α → ℝ)
    (hc : ∀ j ≤ r, Recenter (v j) (φ j)) (hn : ∀ j < r, v (j+1) = magnitude (φ j))
    (hm : Mesh R a ζ n) (hgrid : Grid R q (φ r))
    (D : Finset α) (hext : ∀ i ∉ D, φ r i = c) (hbound : ∀ i, |φ r i| ≤ c)
    {x : ℝ} (hx : x ∈ R) (hl : x - a ≤ 2 * c) (hr : tick a ζ n - x ≤ 2 * c)
    (hk : 0 < k) (hε : 0 ≤ ε) (hacc : 1 ≤ ε * (k : ℝ)) :
    ∃ S, Window R q (φ r) c ε a (tick a ζ n) S ∧
      S.length ≤ (2 * D.card + 2) * (4 * k * (Nat.clog 2 n + 1) + 1) ∧
      0 ≤ tally S (measured f q (φ r)) ∧
      0 ≤ sweep R a (tick a ζ n) (profile f q (φ r)) - tally S (measured f q (φ r)) ∧
      sweep R a (tick a ζ n) (profile f q (φ r)) - tally S (measured f q (φ r)) ≤
        ε * tally S (charge f g q (φ r)) ∧
      tally S (charge f g q (φ r)) ≤ centeredWidth f q (v 0) := by
  obtain ⟨S, hS, hsize⟩ := hm.window hgrid D hext hbound hx hl hr hk hε hacc
  obtain ⟨h₀, h₁, h₂, h₃⟩ := window_estimates hf he hg hq hgrid hε hS
  obtain ⟨h₄, h₅⟩ := fold_local hf he hg hq r v φ hc hn hgrid a (tick a ζ n)
  exact ⟨S, hS, hsize, h₀, sub_nonneg.mpr h₁, h₃, h₂.trans (h₄.trans h₅)⟩

end

end SFM.Folds
