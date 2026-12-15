module

public import SFM.MeasuredSampleBuilds
public import SFM.BucketMedian

/-!
# Selecting the median with measured comparisons

The abstract median may break ties in a way that depends on the whole
real vector. We choose a sorting permutation from the public comparison
matrix alone. The value at the chosen position is the same for all such
permutations, including ties of arbitrary multiplicity.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset SampleGrid Bucket
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] {h : History α} {n k : ℕ}

theorem Measured.select [Fintype ι] {u : Table α → ι → ℝ} {v : Table α → ι}
    (hu : ∀ i, Measured h (fun f => u f i)) (hv : Public h v) :
    Measured h (fun f => u f (v f)) := by
  choose a ha hs using hu
  have hp := Public.vector (w := fun f i => a i f) ha
  exact ⟨_, hp.map₂ hv (fun c i => c i), fun f => hs (v f) f⟩

private theorem sorted_le (x : Fin n → ℝ) (i : Fin n)
    (r s : Equiv.Perm (Fin n))
    (hr : ∀ a b, r a ≤ r b → x b ≤ x a)
    (hs : ∀ a b, s a ≤ s b → x b ≤ x a) :
    x (r.symm i) ≤ x (s.symm i) := by
  by_contra! he
  let u : Fin (i.val+1) → Fin n := fun j => ⟨j.val, by omega⟩
  have hu : Function.Injective u := fun _ _ h => Fin.ext (congrArg (fun z : Fin n => z.val) h)
  have hp (j : Fin (i.val+1)) : s (r.symm (u j)) < i := by
    by_contra! hc
    have h₁ : x (r.symm i) ≤ x (r.symm (u j)) := by
      apply hr
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact Nat.le_of_lt_succ j.isLt
    have h₂ : x (r.symm (u j)) ≤ x (s.symm i) := by
      apply hs
      rw [Equiv.apply_symm_apply]
      exact hc
    exact he.not_ge (h₁.trans h₂)
  let t : Fin (i.val+1) → Fin i.val := fun j => ⟨(s (r.symm (u j))).val, hp j⟩
  have ht : Function.Injective t := by
    intro a b h
    exact hu (r.symm.injective (s.injective (Fin.ext (congrArg (fun z : Fin i.val => z.val) h))))
  have hh := Fintype.card_le_of_injective _ ht
  rw [Fintype.card_fin, Fintype.card_fin] at hh
  omega

private def publicSort (A : Fin n × Fin n → Prop) : Equiv.Perm (Fin n) :=
  if h : ∃ r : Equiv.Perm (Fin n), ∀ i j, r i ≤ r j → A (j,i) then h.choose else Equiv.refl _

private theorem publicSort_spec (x : Fin n → ℝ) :
    let r := publicSort (fun ij => x ij.1 ≤ x ij.2)
    ∀ i j, r i ≤ r j → x j ≤ x i := by
  have h : ∃ r : Equiv.Perm (Fin n), ∀ i j, r i ≤ r j → x j ≤ x i :=
    ⟨rankOf x, fun _ _ e => rankOf_mono x e⟩
  simp only [publicSort, dite_eq_left h]
  exact h.choose_spec

theorem Measured.median {x : Table α → Fin (2*k+1) → ℝ}
    (hx : ∀ i, Measured h (fun f => x f i)) :
    Measured h (fun f => Bucket.median (x f)) := by
  let A := fun (f : Table α) (ij : Fin (2*k+1) × Fin (2*k+1)) => x f ij.1 ≤ x f ij.2
  have hp : Public h A := Public.vector fun ij => (hx ij.1).le (hx ij.2)
  have ht := Measured.select (u := x) hx (hp.map fun a => (publicSort a).symm (middle k))
  have he (f : Table α) : Bucket.median (x f) = x f ((publicSort (A f)).symm (middle k)) := by
    have hr : ∀ i j, rankOf (x f) i ≤ rankOf (x f) j → x f j ≤ x f i :=
      fun _ _ e => rankOf_mono _ e
    have hs := publicSort_spec (x f)
    exact le_antisymm (sorted_le _ _ _ _ hr hs) (sorted_le _ _ _ _ hs hr)
  simp only [he]
  exact ht

/-- Measured coordinates may share queried addresses. -/
def Vector (h : History α) (x : Table α → Fin n → ℝ) :=
  ∀ i, Measured h (fun f => x f i)

namespace Builds

variable [DecidableEq α] {q : ℕ} {p : Table α → Program α ℝ}

theorem draws (hp : ∀ l, h ⊆ l → Builds l q Measured p) (n : ℕ) :
    Builds h (n*q) Vector (fun f => Bucket.draws (p f) n) := by
  induction n generalizing h with
  | zero =>
    simp only [Bucket.draws]
    apply done
    exact fun i => Fin.elim0 i
  | succ n ih =>
    simp only [Nat.succ_mul, Nat.add_comm (n*q) q, Bucket.draws]
    apply bind (hp _ (List.Subset.refl _))
    intro l hl x hx
    apply bind (q' := 0) (ih (h := l) (fun a ha => hp a (fun {_} hq => ha (hl hq))))
    intro a ha v hv
    apply done
    intro i
    cases i using Fin.cases with
    | zero => simpa using hx.mono ha
    | succ i => simpa using hv i

theorem median (hp : ∀ l, h ⊆ l → Builds l q Measured p) (k : ℕ) :
    Builds h ((2*k+1)*q) Measured (fun f => medianOf (p f) k) := by
  unfold medianOf
  apply bind (q' := 0) (draws hp _)
  exact fun _ _ _ hx => done (Measured.median hx)

end Builds
end
end SFM.MeasuredSample
