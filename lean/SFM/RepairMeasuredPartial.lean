module

public import SFM.RepairPartial
public import SFM.MeasuredSampleData

/-!
# Measured partial sums on arbitrary normalized bin minors

The proof uses only the real paid table entries, finitely many affine
additions, and the one possibly partial prefix P. Applications to the
two monotone cumulative functions require just the two more indicated
prefix-intersection addresses.
-/

@[expose] public section
namespace SFM.Repair

open Finset CountSort Greedy SignBase MeasuredSample
open scoped Classical
noncomputable section

variable {α ι : Type} {β : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
  [LinearOrder β] {r : ι ↪ β} {site k : ι → ℕ} {P : Finset ι}
  {h : History α} {G : Table α → Table ι}

private theorem measured_sum_on {τ : Type*} (A : Finset τ) (u : Table α → τ → ℝ)
    (hu : ∀ t ∈ A, Measured h (fun f => u f t)) :
    Measured h (fun f => ∑ t ∈ A, u f t) := by
  induction A using Finset.induction_on with
  | empty => simpa only [sum_empty] using Measured.zero h
  | @insert a A ha ih =>
    simp only [sum_insert ha]
    exact (hu a (mem_insert_self _ _)).add (ih fun _ ht => hu _ (mem_insert_of_mem ht))

theorem measured_partial
    (hs : ∀ i j, r i < r j → site j ≤ site i)
    (hk : ∀ i j, r i < r j → site i = site j → k j ≤ k i)
    (hp : ∀ i ∈ P, ∀ j, r j < r i → j ∈ P)
    (hv : Measured h (fun f => G f P))
    (hr : ∀ i d, Measured h (fun f => G f ((univ.filter (fun j => site i < site j)) ∪
      ((univ.filter (fun j => site i = site j)) ∩ CountSort.top k d)))) (c : ℕ) :
    Measured h (fun f => ∑ i ∈ P ∩ CountSort.top k c, greedyOn r (G f) univ i) := by
  let A := P ∩ CountSort.top k c
  let T := A.image site
  let U := fun t => A.filter (fun i => site i = t)
  let u := fun (f : Table α) (t : ℕ) =>
    G f (earlier site t ∪ U t) - G f (earlier site t)
  have he (f : Table α) :
      ∑ i ∈ A, greedyOn r (G f) univ i = ∑ t ∈ T, u f t := by
    rw [← sum_fiberwise_of_maps_to (t := T) (g := site)
      (fun i hi => mem_image_of_mem _ hi)]
    exact sum_congr rfl fun _ ht => partial_difference hs hk hp ht (G f)
  change Measured h (fun f => ∑ i ∈ A, greedyOn r (G f) univ i)
  simp_rw [he]
  apply measured_sum_on
  intro t ht
  have ht' : t ∈ (P ∩ CountSort.top k c).image site := ht
  obtain ⟨i, _, rfl⟩ := mem_image.mp ht
  have ha : Measured h (fun f => G f (earlier site (site i))) := by
    obtain ⟨d, hd⟩ := earlier_through site k (site i)
    rw [hd]
    exact hr i d
  have hb : Measured h (fun f => G f (earlier site (site i) ∪ U (site i))) := by
    change Measured h (fun f => G f (earlier site (site i) ∪
      ((P ∩ CountSort.top k c).filter (fun j => site j = site i))))
    rcases partial_endpoint hs hk hp ht' with he | he
    · rw [he]; exact hv
    · rw [he]; exact hr i c
  exact hb.sub ha

theorem measured_cumulative
    (hs : ∀ i j, r i < r j → site j ≤ site i)
    (hk : ∀ i j, r i < r j → site i = site j → k j ≤ k i)
    (hp : ∀ i ∈ P, ∀ j, r j < r i → j ∈ P)
    (hv : Measured h (fun f => G f P))
    (hr : ∀ i d, Measured h (fun f => G f (through site k (site i) d)))
    (c : ℕ)
    (h₁ : Measured h (fun f => G f (P ∩ CountSort.top k c)))
    (h₂ : Measured h (fun f => G f (P ∩ CountSort.top k c ∪ CountSort.top k (c+1))))
    (h₃ : Measured h (fun f => G f (CountSort.top k (c+1)))) :
    Measured h (fun f => CountSort.left (G f) (greedyOn r (G f) univ) k c P) ∧
    Measured h (fun f => CountSort.right (G f) (greedyOn r (G f) univ) k c P) :=
  ⟨h₁.sub (measured_partial hs hk hp hv hr c),
    ((h₁.sub (measured_partial hs hk hp hv hr (c+1))).sub h₂).add h₃⟩

end
end SFM.Repair
