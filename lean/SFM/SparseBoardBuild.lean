module
public import SFM.SparseBoard

/-!
# One joint mesh for the two lists of fields

The coarser tick is the strip lattice. The common fields need a
refinement that is fixed once and for all before sampling a support.
Both families then use the same number of discrete phases.
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField Repair Parity
noncomputable section

variable {α χ Z : Type} [Fintype α] [Fintype χ] [Fintype Z] {q ψ : α → ℝ}
  {n d m h A B : ℕ} {s : Budget.Scale} {E : Finset χ} {he : E.Nonempty}
  {a ε ζ r b R : ℝ} {lift : α ↪ χ} {l : χ → χ → ℝ}
  {v : Data χ n} {z : Z → α → ℝ}

theorem Series.board (H : Series s E he l r a ε ζ b d v)
    (lift : α ↪ χ) (hA : 0 < A) (hB : 0 < B) (hband : Bands q ψ m h R ζ)
    (hz : ∀ k i, |z k i| ≤ 8 ∧ aligned 0 (ζ/B) (z k i)) :
    Board (4*h*B) (24*m*A) (origin m R) (ζ/B/A) (R/A)
      q (freshFields lift r a ε ζ d v) z := by
  have hl : R = ((4*h:ℕ):ℝ)*ζ := by simpa using hband.period
  have hy (k i) := H.fresh_lattice lift k i
  exact ⟨lattice_batch hA hB hband.tick hband.positive hl hband.covers hband.positions
    (fun k i => ⟨(hy k i).1,refine_tick (hy k i).2 hB⟩),
    lattice_batch hA hB hband.tick hband.positive hl hband.covers hband.positions hz,
    guard hA hband.positive hband.covers,fun i => (hband.positions i).1,
    fun k i => (hy k i).1,fun k i => (hz k i).1⟩

/-- Select the subdivision count once at birth, independent of any support. -/
structure Subdivision (s : Budget.Scale) (A : ℕ) : Prop where
  positive : 0 < A
  upper : (A:ℝ) ≤ s.p 1
  dyadic : ∃ j : ℕ, A = 2^j

theorem subdivision_near (s : Budget.Scale) {t : ℝ} (ht : 1 ≤ t) (hu : t ≤ s.p 1) :
    ∃ A, Subdivision s A ∧ (A:ℝ) ≤ t ∧ t ≤ 2*(A:ℝ) := by
  obtain ⟨j,hl,hr⟩ := exists_nat_pow_near ht (show (1:ℝ) < 2 by norm_num)
  have h : ((2^j : ℕ):ℝ) ≤ t := by simpa using hl
  refine ⟨2^j,⟨pow_pos (by decide) _,h.trans hu,j,rfl⟩,h,?_⟩
  simpa [pow_succ,mul_comm] using hr.le

theorem subdivision (s : Budget.Scale) : ∃ A, Subdivision s A := by
  have h₁ := s.pzero.ge.trans (s.mono (show (0:ℤ) ≤ 1 by decide))
  obtain ⟨A,h,_⟩ := subdivision_near s h₁ le_rfl
  exact ⟨A,h⟩

namespace Subdivision
variable (S : Subdivision s A)
include S

theorem pitch (hR : 0 ≤ R) : R/A ≤ R ∧ R ≤ s.p 1 * (R/A) :=
  ⟨div_le_self hR (Nat.one_le_cast.mpr S.positive),
    divisions_large (Nat.cast_pos.mpr S.positive) S.upper hR⟩

theorem bound {n : ℕ} (hs : s.n = n) : A ≤ n := by
  exact_mod_cast S.upper.trans ((s.mono (show (1:ℤ) ≤ 32000000 by decide)).trans_eq
    (s.unit.trans hs))

end Subdivision

end
end SFM.Sparse
