module

public import SFM.InternalPricePrint

/-!
# Forms for the signed reference

The branch bit chooses either twice the total launch allowance or its
negative. The possible coefficients are ±1, applied to two copies of
the same supported sum. The bit itself is certified by the marked
sampler rather than inferred from an unsigned coordinate index.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels FiniteMenu MeasuredSample Slab SlabSlack
open scoped Classical
noncomputable section

variable {Q β σ : Type} [DecidableEq β]

def doubleSigned (b : Bool) (a : Form Q) :=
  if b then a.combine a 1 1 else a.combine a (-1) (-1)

def branchForm (a : Form Q) : Reference σ β × Bool → β → Form Q
  | (some (_, some i), b) => fun j => if j = i then doubleSigned b a else FiniteMenu.const 0
  | _ => fun _ => FiniteMenu.const 0

theorem eval_doubleSigned [Fintype Q] (b : Bool) (a : Form Q) (x : Q → ℝ) :
    (doubleSigned b a).eval x = if b then 2 * a.eval x else -(2 * a.eval x) := by
  cases b <;> simp [doubleSigned, Form.eval_combine, two_mul]

variable {n : ℕ} (P : Global n)
  {γ ι Ω J : Type} [Fintype β] [Fintype ι] [DecidableEq ι] [Fintype σ]
  [LinearOrder γ] {r : β ↪ γ} {D : Layout β ι σ} {s : Scale ι}
  {h : List (Finset (Fin n))}
  (H : Family D r s Ω J) (x : Ω → Finset (Fin n) → ℝ)

theorem double_in (b : Bool) {a : Form (Finset (Fin n))} (ha : a ∈ P.sums) :
    doubleSigned b a ∈ P.aggregate := by
  unfold doubleSigned
  split
  · exact aggregate_step P (mem_step ha ha P.one P.one)
  · exact aggregate_step P (mem_step ha ha P.neg P.neg)

theorem double_paid (b : Bool) {a : Form (Finset (Fin n))} (ha : a.Supported h) :
    (doubleSigned b a).Supported h := by
  unfold doubleSigned
  split <;> exact Form.combine_supported ha ha _ _

def reference_printed (hσ : Fintype.card σ ≤ P.bound)
    (a : σ → Form (Finset (Fin n))) (ha : ∀ z, a z ∈ step P.measured P.numbers)
    (hs : ∀ z, (a z).Supported h)
    (he : ∀ o ∈ H.ν.support, ∀ z, (a z).eval (x o) = (H.V o).allowance z) :
    Printed P.aggregate h x (signedRef r H) where
  value := branchForm (totalForm a univ)
  listed u i := by
    rcases u with ⟨_ | ⟨j, _ | k⟩, b⟩
    · exact aggregate_zero P
    · exact aggregate_zero P
    · simp only [branchForm]
      split
      · exact double_in P _ (total_le ha univ (by rw [card_univ]; exact hσ))
      · exact aggregate_zero P
  supported u i := by
    rcases u with ⟨_ | ⟨j, _ | k⟩, b⟩
    · exact const_supported _
    · exact const_supported _
    · simp only [branchForm]
      split
      · exact double_paid _ (total_supported hs _)
      · exact const_supported _
  correct o ho u hu i := by
    have hb : u.2 = refBit r (H.V o) u.1 :=
      (reference H).tagged_pos (fun z => refBit r (H.V z)) hu
    rcases u with ⟨_ | ⟨j, _ | k⟩, b⟩
    · simp [branchForm, signedRef, Draw.tagged, reference, refPrice]
    · simp [branchForm, signedRef, Draw.tagged, reference, refPrice]
    · simp only [refBit] at hb
      by_cases hk : i = k
      · simp [branchForm, signedRef, Draw.tagged, reference, refPrice, hk,
          eval_doubleSigned, hb, eval_total, he o ho, Visit.returned, Visit.total]
      · simp [branchForm, signedRef, Draw.tagged, reference, refPrice, hk]

end
end SFM.InternalPrice
