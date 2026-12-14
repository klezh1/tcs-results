module

public import SFM.BucketGrid
public import Mathlib.Data.Finset.Sort

/-!
# Sampling a pass endpoint from the full cut grid

Choose the endpoint side by a fair coin before sampling the corresponding
orientation of the grid. The two orientations have the same cut mass.
The grid sampler reads only query replies, with a default failure on a
zero-mass cut. Mixing over passes gives the proposal law for a large change.
-/

@[expose] public section

namespace SFM.Bucket

open Finset Interleave SampleGrid SampleGrid.Program

noncomputable section

variable {α β : Type*} [LinearOrder β]

def ordered (s : α ↪ β) (A : Finset α) : List α :=
  let _ := LinearOrder.lift' s s.injective
  A.sort

@[simp] theorem mem_ordered {s : α ↪ β} {A : Finset α} {i : α} :
    i ∈ ordered s A ↔ i ∈ A := by
  let _ := LinearOrder.lift' s s.injective
  exact mem_sort _

theorem ordered_nodup (s : α ↪ β) (A : Finset α) : (ordered s A).Nodup := by
  let _ := LinearOrder.lift' s s.injective
  exact sort_nodup _ _

theorem ordered_pairwise (s : α ↪ β) (A : Finset α) :
    (ordered s A).Pairwise (fun i j => s i < s j) := by
  let _ := LinearOrder.lift' s s.injective
  exact A.sortedLT_sort.pairwise

variable [DecidableEq α]

def atom (i : α) : Finset α := {i}

theorem cover_atom (l : List α) : cover atom l = l.toFinset := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [cover, ih, List.toFinset_cons]
    ext
    simp [atom]

@[simp] theorem cover_ordered (s : α ↪ β) (A : Finset α) : cover atom (ordered s A) = A := by
  rw [cover_atom]
  ext
  simp

private theorem ordered_prefix {s : α ↪ β} {A : Finset α} {i : α} {u v : List α}
    (he : ordered s A = u ++ i :: v) : cover atom u = A.filter fun j => s j < s i := by
  have hp := ordered_pairwise s A
  rw [he, List.pairwise_append, List.pairwise_cons] at hp
  ext j
  rw [cover_atom, List.mem_toFinset, mem_filter, ← mem_ordered (s := s), he,
    List.mem_append, List.mem_cons]
  constructor
  · intro hj
    exact ⟨.inl hj, hp.2.2 j hj i (List.mem_cons_self)⟩
  · rintro ⟨h | rfl | hj, hlt⟩
    · exact h
    · exact False.elim (lt_irrefl _ hlt)
    · exact False.elim (hlt.not_ge (hp.2.1.1 j hj).le)

variable [Fintype α] {f : Finset α → ℝ} {y : α → ℝ} {D : ℝ}

theorem cut_mass (he : f ∅ = 0) (A : Finset α) :
    mass f ∅ A Aᶜ = f A + f Aᶜ - f univ := by
  simp [mass, he]

theorem cut_nonneg (hf : IsSubmodular f) (A : Finset α) : 0 ≤ mass f ∅ A Aᶜ :=
  mass_nonneg hf _ (disjoint_left.mpr fun _ hi hj => mem_compl.mp hj hi)

/-- The row has exactly the incident-mass probability, including tied prices
and zero cut width. -/
theorem row_probability (hf : IsSubmodular f) (s : α ↪ β) {A : Finset α} {i : α}
    (hi : i ∈ A) :
    mean f (inside [i] (ordered s Aᶜ)) (sample atom ∅ (ordered s A) (ordered s Aᶜ)) =
      endpoint s f A i / mass f ∅ A Aᶜ := by
  obtain ⟨u, v, hu⟩ := List.mem_iff_append.mp (mem_ordered.mpr hi : i ∈ ordered s A)
  have he : u ++ [i] ++ v = ordered s A := (List.append_cons u i v).symm.trans hu.symm
  have hp := ordered_prefix hu
  have ht := sample_subrectangle atom hf ∅ (a := u) (u := [i]) (b := v)
    (c := []) (v := ordered s Aᶜ) (d := []) (by rw [he]; exact ordered_nodup _ _)
    (by simpa using ordered_nodup s Aᶜ) (by
      rw [he, List.nil_append, List.append_nil, cover_ordered, cover_ordered]
      exact disjoint_left.mpr fun _ h h' => mem_compl.mp h' h)
  rw [he, List.nil_append, List.append_nil, hp, cover_ordered, cover_ordered] at ht
  rw [ht, endpoint_mass hf s hi]
  simp [cover, atom]

/-- Probability test for one proposed label. -/
def hit (i : α) (o : Option α) : ℝ := if o = some i then 1 else 0

/-- Record a row endpoint only for pairs in the prescribed cut. -/
def takeRow (A : Finset α) : Option (α × α) → Program α (Option α)
  | none => .done none
  | some (i,j) => .done (if i ∈ A ∧ j ∈ Aᶜ then some i else none)

def rowSampler (s : α ↪ β) (A : Finset α) (M : ℝ) : Program α (Option α) :=
  readMass ∅ A Aᶜ fun w =>
    .toss (fraction w M) (fraction_valid _ _)
      (bind (takeRow A) (sample atom ∅ (ordered s A) (ordered s Aᶜ))) (.done none)

omit [Fintype α] [DecidableEq α] in
theorem mean_zero {γ : Type*} (f : Finset α → ℝ) (p : Program α γ) :
    mean f (fun _ => 0) p = 0 := by
  induction p with
  | done => rfl
  | ask S k ih => exact ih _
  | toss p hp l r il ir => simp only [mean, il, ir, mul_zero, zero_add]

theorem Valid.rowSampler_law (h : Valid f y D) (s : α ↪ β) (A : Finset α)
    {M : ℝ} (hM : D ≤ M) (i : α) :
    M * mean f (hit i) (rowSampler s A M) = if i ∈ A then endpoint s f A i else 0 := by
  have hn := cut_nonneg h.submod A
  have hm : mass f ∅ A Aᶜ ≤ M := by rw [cut_mass h.normalized]; exact (h.width A).trans hM
  rw [rowSampler, mean_readMass, mean, mean, mean_bind]
  simp only [show hit i none = 0 by simp [hit], mul_zero, add_zero, ← mul_assoc,
    mass_mul_fraction hn hm]
  by_cases hi : i ∈ A
  · have he : (fun o => mean f (hit i) (takeRow A o)) = inside [i] (ordered s Aᶜ) := by
      funext o
      rcases o with _ | ⟨j,k⟩
      · simp [mean, takeRow, hit, inside]
      · by_cases hj : j = i
        · subst j
          by_cases hk : k ∈ A <;> simp [mean, takeRow, hit, inside, hi, hk]
        · simp only [takeRow, mean, hit, inside, List.mem_singleton, hj, false_and, ↓reduceIte]
          split <;> simp [hj]
    rw [ite_eq_left hi, he, row_probability h.submod s hi]
    rcases hn.eq_or_lt with hz | hpos
    · have hrow : endpoint s f A i ≤ mass f ∅ A Aᶜ := by
        rw [cut_mass h.normalized, ← endpoint_side h.submod h.normalized s]
        exact single_le_sum (fun _ _ => abs_nonneg _) hi
      rw [← hz, zero_mul]
      exact le_antisymm (abs_nonneg _) (hrow.trans_eq hz.symm)
    · exact mul_div_cancel₀ _ hpos.ne'
  · have he : (fun o => mean f (hit i) (takeRow A o)) = fun _ => 0 := by
      funext o
      rcases o with _ | ⟨j,k⟩
      · simp [mean, takeRow, hit]
      · by_cases hv : j ∈ A ∧ k ∈ Aᶜ
        · have hn : j ≠ i := fun e => hi (e ▸ hv.1)
          simp only [takeRow, ite_eq_left hv, mean, hit, Option.some.injEq, ite_eq_right hn]
        · simp only [takeRow, ite_eq_right hv, mean, hit, reduceCtorEq, ↓reduceIte]
    rw [ite_eq_right hi, he, mean_zero, mul_zero]

def passSampler (s : α ↪ β) (A : Finset α) (M : ℝ) : Program α (Option α) :=
  .toss (1 / 2) (by constructor <;> norm_num) (rowSampler s A M) (rowSampler s Aᶜ M)

theorem Valid.passSampler_law (h : Valid f y D) (s : α ↪ β) (A : Finset α)
    {M : ℝ} (hM : D ≤ M) (i : α) :
    2 * M * mean f (hit i) (passSampler s A M) = endpoint s f A i := by
  have h₁ := h.rowSampler_law s A hM i
  have h₂ := h.rowSampler_law s Aᶜ hM i
  rw [endpoint_compl] at h₂
  rw [passSampler, mean]
  by_cases hi : i ∈ A <;> simp only [mem_compl, hi, not_true_eq_false, not_false_eq_true,
    ↓reduceIte] at h₁ h₂ <;> linarith only [h₁, h₂]

/-- Uniform pass selection followed by the width coin, grid and fair endpoint. -/
def gridProbability (r : α ↪ ℕ) (s : α ↪ β) (f : Finset α → ℝ) (L : ℕ) (M : ℝ)
    (i : α) : ℝ :=
  avg fun t : Fin L => mean f (hit i) (passSampler (stage r s t) (lowBit s t) M)

theorem Valid.gridProbability_law (h : Valid f y D) (r : α ↪ ℕ) (s : α ↪ β)
    {M : ℝ} (hM : D ≤ M) (hpos : 0 < M) {L : ℕ} (hL : 0 < L) (i : α) :
    gridProbability r s f L M i = incident r s f L i / (2 * L * M) := by
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [gridProbability, avg, Fintype.card_fin, eq_div_iff (by positivity : 2 * (L : ℝ) * M ≠ 0)]
  rw [show 2 * (L : ℝ) * M = L * (2 * M) by ring, ← mul_assoc, div_mul_cancel₀ _ hl.ne',
    mul_comm, mul_sum, incident, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun t _ => h.passSampler_law _ _ hM i

end

end SFM.Bucket
