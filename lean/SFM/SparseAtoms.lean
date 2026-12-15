module
public import SFM.SparseClearance
public import SFM.PressureAssembly
import Mathlib.Tactic.Positivity

/-!
# From connected threshold components to the internal tree bound

Starting with a representative, add only an edge reaching a new label.
The certificate has at most one edge per nonrepresentative. Connectivity
is used at birth, while the sum of lengths is taken at the launch law.
-/

@[expose] public section
namespace SFM.Sparse
open Budget Finset Pressure PressureAssembly
noncomputable section

variable {α : Type*} [DecidableEq α] {A : Finset α} {d₀ d : α → α → ℝ}
  {s : Scale} {τ : ℝ}

/-- No nontrivial cut disconnects the threshold graph. -/
def Connected (A : Finset α) (d₀ : α → α → ℝ) (τ : ℝ) : Prop :=
  ∀ U ⊆ A, U.Nonempty → U ≠ A →
    ∃ i ∈ U, ∃ j ∈ A \ U, d₀ i j ≤ τ

private theorem growing (hc : Connected A d₀ τ) (U : Finset α)
    (hs : U ⊆ A) (hn : U.Nonempty) :
    ∃ F : Finset (α × α), F.card + U.card ≤ A.card ∧
    (∀ e ∈ F, e.1 ∈ A ∧ e.2 ∈ A ∧ d₀ e.1 e.2 ≤ τ) ∧
    (∀ V ⊆ A, U ⊆ V → V ≠ A → ∃ e ∈ F, e.1 ∈ V ∧ e.2 ∈ A \ V) := by
  by_cases hu : U = A
  · subst U
    refine ⟨∅, by simp, by simp, ?_⟩
    exact fun V hV hsub hv => False.elim (hv (Subset.antisymm hV hsub))
  obtain ⟨i, hi, j, hj, hd⟩ := hc U hs hn hu
  obtain ⟨hjA, hjU⟩ := mem_sdiff.mp hj
  obtain ⟨F, hF, hcost, hcuts⟩ := growing hc (insert j U)
    (insert_subset hjA hs) (insert_nonempty _ _)
  refine ⟨insert (i,j) F, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hjU] at hF
    have hb := card_insert_le (i,j) F
    omega
  · intro e he
    rcases mem_insert.mp he with rfl | hf
    · exact ⟨hs hi, hjA, hd⟩
    · exact hcost _ hf
  · intro V hV hsub hv
    by_cases hjV : j ∈ V
    · obtain ⟨e, he, h1, h2⟩ := hcuts V hV (insert_subset hjV hsub) hv
      exact ⟨e, mem_insert_of_mem he, h1, h2⟩
    exact ⟨(i,j), mem_insert_self _ _, hsub hi, mem_sdiff.mpr ⟨hjA, hjV⟩⟩
termination_by A.card - U.card
decreasing_by
  have hb := card_lt_card (show U ⊂ A from ⟨hs, fun h => hu (Subset.antisymm hs h)⟩)
  rw [card_insert_of_notMem hjU]
  omega

theorem Connected.tree (hc : Connected A d₀ τ) {x : α} (hx : x ∈ A) :
    ∃ F : Finset (α × α), F.card + 1 ≤ A.card ∧ Spans A F ∧
      ∀ e ∈ F, e.1 ∈ A ∧ e.2 ∈ A ∧ d₀ e.1 e.2 ≤ τ := by
  obtain ⟨F, hF, hcost, hcuts⟩ :=
    growing hc {x} (singleton_subset_iff.mpr hx) (singleton_nonempty x)
  refine ⟨F, by simpa using hF, ?_, hcost⟩
  intro V hV hn hv
  by_cases h : x ∈ V
  · obtain ⟨e, he, hi, hj⟩ := hcuts V hV (singleton_subset_iff.mpr h) hv
    exact ⟨e,he,Or.inl ⟨hi,hj⟩⟩
  have hne : A \ V ≠ A := by
    obtain ⟨y, hy⟩ := hn
    intro he
    have hmem : y ∈ A \ V := he.symm ▸ hV hy
    exact (mem_sdiff.mp hmem).2 hy
  obtain ⟨e, he, hi, hj⟩ := hcuts (A \ V) sdiff_subset
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hx,h⟩)) hne
  have hj' : e.2 ∈ V := by
    by_contra hh
    exact (mem_sdiff.mp hj).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,hh⟩)
  exact ⟨e,he,Or.inr ⟨hj',hi⟩⟩

theorem Connected.bound (hc : Connected A d₀ (s.p (-31680000))) {x : α} (hx : x ∈ A)
    (hsize : (A.card : ℝ) ≤ s.p 32000)
    (hoff : ∀ i ∈ A, ∀ j ∈ A, d₀ i j ≤ s.p (-31680000) → d i j ≤ 2 * d₀ i j) :
    Probe.TreeBound A x d (treeCost s) := by
  obtain ⟨F, hF, hs, he⟩ := hc.tree hx
  refine ⟨hx, F, hs, ?_⟩
  have ht : (F.card : ℝ) ≤ s.p 32000 :=
    (Nat.cast_le.mpr (by omega : F.card ≤ A.card)).trans hsize
  calc
    _ ≤ ∑ _ ∈ F, 2 * s.p (-31680000) := by
      refine sum_le_sum fun e he' => ?_
      obtain ⟨hi, hj, hd⟩ := he _ he'
      exact (hoff _ hi _ hj hd).trans (mul_le_mul_of_nonneg_left hd zero_le_two)
    _ = F.card * (2 * s.p (-31680000)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ s.p 32000 * (2 * s.p (-31680000)) :=
      mul_le_mul_of_nonneg_right ht (mul_nonneg zero_le_two (s.nn _))
    _ ≤ treeCost s := by
      rw [mul_left_comm, s.mul, treeCost]
      exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 32) (s.nn _)).trans
        (s.step_le (by decide))

theorem singleton_tree {x : α} {η : ℝ} (hd : 0 ≤ η) :
    Probe.TreeBound {x} x d η := by
  refine ⟨mem_singleton_self _, ∅, ?_, by simpa⟩
  intro U hu hn hne
  obtain ⟨i, hi⟩ := hn
  have he := mem_singleton.mp (hu hi)
  exact False.elim (hne (Subset.antisymm hu (singleton_subset_iff.mpr (he ▸ hi))))

theorem tree_mono {x : α} {η u : ℝ} (h : Probe.TreeBound A x d η) (hle : η ≤ u) :
    Probe.TreeBound A x d u := by
  obtain ⟨hx, F, hs, hc⟩ := h
  exact ⟨hx, F, hs, hc.trans hle⟩

end
end SFM.Sparse
