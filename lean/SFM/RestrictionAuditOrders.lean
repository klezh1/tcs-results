module

public import SFM.PriceTransportCount
public import Mathlib.Data.Fintype.Pi

/-!
# Finite priority families through stable sorting

The codomain of a sorted priority contains a natural number. Only a
bounded collection of labels occurs. Restrictions to smaller index
sets may be performed independently of the choice of sorted order.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Orders
open Finset
open scoped Classical
noncomputable section

variable {α γ ι : Type} [Fintype α] (E : Finset (α ↪ γ)) (K : ℕ)

def sort : Finset (α ↪ ℕᵒᵈ ×ₗ γ) :=
  univ.image fun z : ↥E × (α → Fin (K+1)) => CountSort.sorted z.1.val (fun a => (z.2 a).val)

theorem sort_mem {e : α ↪ γ} {k : α → ℕ} (he : e ∈ E) (hk : ∀ a, k a ≤ K) :
    CountSort.sorted e k ∈ sort E K :=
  mem_image.mpr ⟨(⟨e,he⟩,fun a => ⟨k a,Nat.lt_succ_of_le (hk a)⟩),mem_univ _,rfl⟩

theorem lift_mem {e : α ↪ γ} {k : ι → ℕ} (he : e ∈ E) (hk : ∀ i, k i ≤ K)
    (o : α → Option ι) :
    CountSort.sorted e (fun a => (o a).elim 0 k) ∈ sort E K := by
  apply sort_mem E K he
  intro a
  cases o a with
  | none => exact Nat.zero_le _
  | some i => exact hk i

def restrict (ι : Type) [Fintype ι] : Finset (ι ↪ γ) :=
  univ.image fun z : (ι ↪ α) × ↥E => z.1.trans z.2.val

theorem restrict_mem [Fintype ι] {e : α ↪ γ} (he : e ∈ E) (u : ι ↪ α) :
    u.trans e ∈ restrict E ι := mem_image.mpr ⟨(u,⟨e,he⟩),mem_univ _,rfl⟩

end
end SFM.RestrictionAudit.Orders
