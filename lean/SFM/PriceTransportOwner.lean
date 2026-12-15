module

public import SFM.PriceTransportMass

/-!
# Active signatures and their representatives

A fixed public rank chooses the least label of every active fibre.
If a fibre contains any label too near the dummy, the entire fibre
maps to the dummy. Refinement preserves an inactive parent whenever
a child is inactive.
-/

@[expose] public section
namespace SFM.PriceTransport.Mesh
open Finset Travel
open scoped Classical
noncomputable section

variable {ι β A B : Type*} [Fintype ι] [LinearOrder β]
  (e : ι ↪ β) (ρ : ι → ℝ) (s : ℝ) (C : ι → A)

def fibre (i : ι) := univ.filter fun j => C j = C i

@[simp] theorem mem_fibre (i j : ι) : j ∈ fibre C i ↔ C j = C i := by simp [fibre]

theorem self (i : ι) : i ∈ fibre C i := (mem_fibre _ _ _).mpr rfl

theorem full (i : ι) : (fibre C i).Nonempty := ⟨i,self C i⟩

def active (i : ι) := ∀ j ∈ fibre C i, s ≤ ρ j

def least (S : Finset ι) (hs : S.Nonempty) :=
  Classical.choose (exists_min_image S e hs)

def owner (i : ι) :=
  if active ρ s C i then some (least e _ (full C i)) else none

theorem owner_eq {i j : ι} (he : C i = C j) :
    owner e ρ s C i = owner e ρ s C j := by
  have hf : fibre C i = fibre C j := by simp only [fibre, he]
  have ha : active ρ s C i = active ρ s C j := by simp only [active,hf]
  unfold owner
  simp only [ha, hf]

theorem owner_mem {i k : ι} (he : owner e ρ s C i = some k) :
    k ∈ fibre C i ∧ ∀ j ∈ fibre C i, e k ≤ e j := by
  rw [owner] at he
  split at he
  · obtain rfl := Option.some.inj he
    exact Classical.choose_spec (exists_min_image _ e (full C i))
  · contradiction

theorem owner_active {i : ι} (h : owner e ρ s C i ≠ none) : s ≤ ρ i := by
  by_cases ha : active ρ s C i
  · exact ha i (self _ _)
  exact (h (ite_eq_right ha)).elim

theorem none_iff (i : ι) :
    owner e ρ s C i = none ↔ ∃ j ∈ fibre C i, ρ j < s := by
  simp [owner,active]

theorem owner_nested {r : ℝ} {F : ι → B} (hr : r ≤ s)
    (h : ∀ i j, F i = F j → C i = C j) :
    Travel.Refines (owner e ρ s C) (owner e ρ r F) := by
  intro i
  cases he : owner e ρ r F i with
  | none =>
    obtain ⟨j,hj,hρ⟩ := (none_iff e ρ r F i).mp he
    exact ((none_iff e ρ s C i).mpr ⟨j, (mem_fibre _ _ _).mpr
      (h _ _ ((mem_fibre _ _ _).mp hj)), hρ.trans_le hr⟩).symm
  | some j =>
    have hj := (owner_mem _ _ _ _ he).1
    exact owner_eq e ρ s C (h j i ((mem_fibre _ _ _).mp hj))

theorem terminal (h : Function.Injective C) (hρ : ∀ i, s ≤ ρ i) (i : ι) :
    owner e ρ s C i = some i := by
  cases he : owner e ρ s C i with
  | none =>
    obtain ⟨j,_,hj⟩ := (none_iff _ _ _ _ _).mp he
    exact (hj.not_ge (hρ j)).elim
  | some j =>
    exact congrArg some (h ((mem_fibre _ _ _).mp (owner_mem _ _ _ _ he).1))

theorem displacement {D : ι → ι → ℝ} {R : ℝ} (hs : 0 ≤ s)
    (hd : ∀ i j, C i = C j → D i j ≤ R) (hl : ∀ i j, ρ i - ρ j ≤ D i j)
    (i : ι) : cost D ρ (some i) (owner e ρ s C i) ≤ R + s := by
  cases he : owner e ρ s C i with
  | none =>
    obtain ⟨j,hj,hρ⟩ := (none_iff e ρ s C i).mp he
    have hi := hd i j ((mem_fibre _ _ _).mp hj).symm
    rw [cost]
    linarith only [hl i j, hi, hρ]
  | some j =>
    have hj := (owner_mem _ _ _ _ he).1
    exact (min_le_left _ _).trans ((hd i j ((mem_fibre _ _ _).mp hj).symm).trans
      (le_add_of_nonneg_right hs))

end
end SFM.PriceTransport.Mesh
