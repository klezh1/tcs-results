module

public import SFM.PriceTransportDiameter

/-!
# The tile quotient of a minor

The formula for the actual grid mass is *exactly* the symmetric
width of the corresponding mask of representatives. In particular
the average calibration cost uses only the diameter of the quotient.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset Interleave Pass Widths Competitor
open scoped Classical
noncomputable section

variable {α ι T : Type*} [DecidableEq α] [DecidableEq T]
  (A : ι → Finset α) (P : Finset α) (u : List ι) (tile : ι → T)

def expand (S : Finset T) :=
  cover A (u.filter (fun i => decide (tile i ∈ S)))

def quotient (f : Finset α → ℝ) (S : Finset T) :=
  f (P ∪ expand A u tile S) - f P

theorem expand_mem {x : α} {S : Finset T} :
    x ∈ expand A u tile S ↔ ∃ i ∈ u, tile i ∈ S ∧ x ∈ A i := by
  unfold expand
  induction u with
  | nil => simp [cover]
  | cons i u ih =>
    rw [List.filter_cons]
    by_cases hi : tile i ∈ S <;>
      simp [hi, cover, ih, or_and_right, exists_or]

theorem expand_union (S R : Finset T) :
    expand A u tile (S ∪ R) = expand A u tile S ∪ expand A u tile R := by
  ext x
  simp only [expand_mem, mem_union, or_and_right, and_or_left, exists_or]

theorem expand_inter (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (S R : Finset T) :
    expand A u tile (S ∩ R) = expand A u tile S ∩ expand A u tile R := by
  ext x
  simp only [expand_mem, mem_inter]
  constructor
  · rintro ⟨i,hi,⟨hs,hr⟩,hx⟩
    exact ⟨⟨i,hi,hs,hx⟩,⟨i,hi,hr,hx⟩⟩
  · rintro ⟨⟨i,hi,hs,hx⟩,⟨j,_,hr,hx'⟩⟩
    have he : i = j := by
      by_contra h
      exact disjoint_left.mp (ha i j h) hx hx'
    subst j
    exact ⟨i,hi,⟨hs,hr⟩,hx⟩

theorem quotient_submodular (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    {f : Finset α → ℝ} (hf : IsSubmodular f) : IsSubmodular (quotient A P u tile f) := by
  intro S R
  have he : P ∪ (expand A u tile S ∪ expand A u tile R) =
      (P ∪ expand A u tile S) ∪ (P ∪ expand A u tile R) := by
    ext x
    simp only [mem_union]
    tauto
  unfold quotient
  rw [expand_union, expand_inter _ _ _ ha, union_inter_distrib_left, he]
  linarith only [hf (P ∪ expand A u tile S) (P ∪ expand A u tile R)]

@[simp] theorem quotient_empty (f : Finset α → ℝ) : quotient A P u tile f ∅ = 0 := by
  simp [quotient, expand, cover]

variable [Fintype T]

theorem expand_univ : expand A u tile univ = cover A u := by
  simp [expand]

theorem expand_compl (S : Finset T) :
    expand A u tile Sᶜ = cover A (u.filter fun i => !decide (tile i ∈ S)) := by
  refine congrArg (cover A) (List.filter_congr ?_)
  exact fun _ _ => by simp

theorem volume_quotient (S : Finset T) (f : Finset α → ℝ) :
    volume A P [u] (fun i => decide (tile i ∈ S)) f =
      cutWidth (quotient A P u tile f) S := by
  rw [volume, mass, cutWidth, quotient_empty, quotient, quotient, quotient,
    expand_univ, expand_compl]
  simp only [front, back, List.flatten_cons, List.flatten_nil, List.append_nil,
    expand, union_assoc, cover_filter_union]
  ring

theorem volume_mask (y : T → ℝ) (j : ℕ) (t : ℝ) (f : Finset α → ℝ) :
    volume A P [u] (fun i => Bins.mask y j t (tile i)) f =
      cutWidth (quotient A P u tile f) (upperSet y ((j : ℝ) + t)) := by
  simpa only [Bins.mask, upperSet, mem_filter, mem_univ, true_and] using
    volume_quotient A P u tile (upperSet y ((j : ℝ) + t)) f

end
end SFM.PriceTransport
