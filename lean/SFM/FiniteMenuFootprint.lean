module

public import SFM.RepairReset
public import Mathlib.Data.Int.Interval

/-!
# Only a short interval of half-ticks can change

Each supported threshold test at an integer site can move to either
side of that site by at most H half-ticks. A changed answer then lies
in the enlargement of one of the traced mark intervals. The estimate
uses the number of marks even when one mark moves many coordinates.
-/

@[expose] public section
namespace SFM.FiniteMenu.Footprint
open Finset Repair
open scoped Classical
noncomputable section

variable {β η K : Type*} {H D : ℕ} (C : Finset η) (a b : η → ℕ)

def halo (H i j : ℕ) : Finset ℤ :=
  Icc (2 * (min i j : ℕ) - (H : ℤ)) (2 * (max i j : ℕ) + (H : ℤ))

theorem size {i j : ℕ} (h : displacement i j ≤ D) :
    (halo H i j).card ≤ 2 * D + 2 * H + 1 := by
  rw [halo,Int.card_Icc]
  unfold displacement at h
  omega

def dirty (H : ℕ) := C.biUnion fun e => halo H (a e) (b e)

theorem count (h : ∀ i ∈ C, displacement (a i) (b i) ≤ D) :
    (dirty C a b H).card ≤ C.card * (2 * D + 2 * H + 1) :=
  per_reader (fun i hi => size (h i hi))

variable {x y : Layout β K} {Z : Finset β} {t : ℤ}

theorem near (hh : 0 < H) (ht : t ∉ dirty C a b H)
    (hc : trace x y Z ⊆ C.biUnion fun e => segment (a e) (b e))
    {i : β} (hi : i ∈ Z) :
    t ∉ halo H (x.pos i) (y.pos i) := by
  intro hm
  rw [halo,mem_Icc] at hm
  let j := max (min (x.pos i) (y.pos i)) (min (max (x.pos i) (y.pos i)) (t/2).toNat)
  have hj : j ∈ segment (x.pos i) (y.pos i) := by rw [mem_segment]; unfold j; omega
  obtain ⟨e,he,hj'⟩ := mem_biUnion.mp (hc (mem_biUnion.mpr ⟨i,hi,hj⟩))
  apply ht
  refine mem_biUnion.mpr ⟨e,he,?_⟩
  rw [mem_segment] at hj'
  rw [halo,mem_Icc]
  unfold j at hj'
  omega

theorem stable (hh : 0 < H) (ht : t ∉ dirty C a b H)
    (hc : trace x y Z ⊆ C.biUnion fun e => segment (a e) (b e))
    (P Q : β → Prop) (fixed : ∀ i ∉ Z, P i ↔ Q i)
    (px : ∀ i, (P i → t ≤ 2*(x.pos i : ℤ)+H) ∧ (¬P i → 2*(x.pos i : ℤ)-H ≤ t))
    (py : ∀ i, (Q i → t ≤ 2*(y.pos i : ℤ)+H) ∧ (¬Q i → 2*(y.pos i : ℤ)-H ≤ t))
    (i : β) : P i ↔ Q i := by
  by_cases hi : i ∈ Z
  · have hm := near C a b hh ht hc hi
    rw [halo,mem_Icc] at hm
    constructor
    · intro h
      by_contra hn
      have := (px i).1 h
      have := (py i).2 hn
      omega
    · intro h
      by_contra hn
      have := (py i).1 h
      have := (px i).2 hn
      omega
  exact fixed i hi

end
end SFM.FiniteMenu.Footprint
