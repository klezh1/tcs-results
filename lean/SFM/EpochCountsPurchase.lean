module

public import SFM.EpochCountsMemory

/-!
# Buying the addresses of changed low bundles

An address shared by several slots is paid only once. A stable slot can
use earlier measurements, including any repairs already charged to a
reset. The charge is exactly the local installed-label account.
-/

@[expose] public section
namespace SFM.Prior.Control.MemoryAt
open Finset Budget RestrictionAudit
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {g : Ground n} {s : Scale} {D : Grid s n}
  (A : MemoryAt s D ι g) (X : ι → SetAt n) (b : ℕ) (last : Option (MemoryAt s D ι g))
  (book : Position D g → Finset (SetAt n))

def Builds (rate : ℝ) := ∀ w : Position D g, D.radius w.1 ≤ s.p (-960000) →
  ((book w).card : ℝ) ≤ rate * ((A.piece X b w).card : ℝ)

def purchase :=
  ((univ.filter (fun w : Position D g => D.radius w.1 ≤ s.p (-960000))).filter
    (fun w => A.piece X b w ≠ prior X b last w)).biUnion book

variable {rate : ℝ}
theorem price (hb : A.Builds X b book rate) :
    ((A.purchase X b last book).card : ℝ) ≤ rate * A.installed X b last := by
  unfold purchase
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum,sum_filter,installed,mul_sum]
  refine sum_le_sum fun w hw => ?_
  by_cases he : A.piece X b w = prior X b last w
  · simp [he]
  · simpa only [ite_eq_left he,ite_eq_right he] using hb w (mem_filter.mp hw).2

theorem free_empty (hb : A.Builds X b book rate) (w : Position D g)
    (hl : D.radius w.1 ≤ s.p (-960000)) (he : A.piece X b w = ∅) :
    book w = ∅ := by
  have h := hb w hl
  rw [he,card_empty,Nat.cast_zero,mul_zero] at h
  exact card_eq_zero.mp (Nat.cast_nonpos.mp h)

theorem complete {h : List (SetAt n)} (hb : A.Builds X b book rate)
    (previous : ∀ w : Position D g, D.radius w.1 ≤ s.p (-960000) →
      A.piece X b w = prior X b last w → A.piece X b w ≠ ∅ → book w ⊆ h.toFinset)
    (paid : A.purchase X b last book ⊆ h.toFinset) :
    ∀ w : Position D g, D.radius w.1 ≤ s.p (-960000) → book w ⊆ h.toFinset := by
  intro w hl
  by_cases he : A.piece X b w = ∅
  · rw [A.free_empty X b book hb w hl he]
    exact empty_subset _
  by_cases heq : A.piece X b w = prior X b last w
  · exact previous w hl heq he
  · exact fun _ hx => paid (mem_biUnion.mpr ⟨w,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hl⟩,heq⟩,hx⟩)

end
end SFM.Prior.Control.MemoryAt
