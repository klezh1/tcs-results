module
public import SFM.SparseBatchBuild
public import SFM.SparseTile
import Mathlib.Tactic.Positivity

/-!
# The fresh mask batch from the actual sparse list

Inactive entries are zero fields. The total number of fresh shifts
is the number of ticks in the period and does not involve the mesh
subdivision count. The same period determines the grid for any
finer common list.
-/

@[expose] public section
namespace SFM.Sparse
open BaseField Repair Parity Finset
noncomputable section

variable {ι χ : Type} [Fintype χ] {q ψ : ι → ℝ}
  {n d m h A : ℕ} {s : Budget.Scale} {E : Finset χ} {he : E.Nonempty}
  {a ε ζ r b R : ℝ} {lift : ι ↪ χ} {l : χ → χ → ℝ}
  {v : Data χ n} {k : FieldIndex n (Fintype.card χ)}

theorem Bands.phase_limit (H : Bands q ψ m h R ζ) (hm : 1 ≤ (m:ℝ)*ζ)
    (hR : R ≤ 8) : 4*h ≤ 8*m := by
  have hh : (4:ℝ)*h ≤ 8*m := by
    apply le_of_mul_le_mul_right _ H.tick
    rw [← H.period,mul_assoc]
    exact hR.trans (le_mul_of_one_le_right (by norm_num) hm)
  exact_mod_cast hh

theorem Series.range (H : Series s E he l r a ε ζ b d v)
    (k : FieldIndex n (Fintype.card χ)) (x : χ) :
    |entry r a ε ζ d v k x| ≤ 8 := by
  unfold entry
  split
  · next ha =>
    obtain ⟨hl,hh⟩ := (H.fold k).toInput.range' H.grid.positive.le H.grid.lt_one H.grid.tick.pos x
    rw [abs_of_nonneg hl]
    rw [← H.grid.identity k.1] at hh
    exact hh.trans ((mul_le_of_le_one_left (H.grid.span.height_pos _).le
      H.grid.span.slope_max).trans (ha.2.trans H.grid.span.rate))
  · norm_num

theorem Series.fresh_lattice (H : Series s E he l r a ε ζ b d v)
    (lift : ι ↪ χ) (k : Option (FieldIndex n (Fintype.card χ))) (i : ι) :
    |freshFields lift r a ε ζ d v k i| ≤ 8 ∧
      aligned 0 ζ (freshFields lift r a ε ζ d v k i) := by
  cases k with
  | none =>
    change |(0:ℝ)| ≤ 8 ∧ aligned 0 ζ 0
    exact ⟨by norm_num,0,by norm_num⟩
  | some t =>
    obtain ⟨m,_,hm⟩ := H.lattice t (lift i)
    exact ⟨H.range t (lift i),(m:ℤ),by simpa [freshFields,plain] using hm⟩

variable [Fintype ι]

theorem Series.batch (H : Series s E he l r a ε ζ b d v)
    (lift : ι ↪ χ) (hA : 0 < A) (hband : Bands q ψ m h R ζ) :
    Batch (4*h) (24*m*A) (origin m R) (ζ/A) (R/A) q (freshFields lift r a ε ζ d v) := by
  have hl : R = ((4*h:ℕ):ℝ)*ζ := by simpa using hband.period
  have hh := lattice_batch (B := 1) hA (by decide) hband.tick hband.positive hl hband.covers
    hband.positions (z := freshFields lift r a ε ζ d v)
    (fun k i => by simpa using H.fresh_lattice lift k i)
  simpa using hh

theorem Series.public_mesh (H : Series s E he l r a ε ζ b d v)
    (lift : ι ↪ χ) (hA : 0 < A) (ha : 2*a ≤ 1)
    (hq : ∀ i, (0 ≤ q i ∧ q i ≤ 1) ∧ aligned 0 ζ (q i))
    (k : FieldIndex n (Fintype.card χ))
    (i : Families (count a (span ζ d) r k.1)) :
    let R := period ζ (d+k.1) i.1
    let L := 4 * quarter (d+k.1) i.1
    L ≤ 8*n^2 ∧ Batch L (24*n^2*A) (origin (n^2) R) (ζ/A) (R/A)
      q (freshFields lift r a ε ζ d v) := by
  classical
  have B := (H.deck (lift := lift) hq k).bands _ i.1.isLt
  refine ⟨Bands.phase_limit B (H.grid.tick.cover_size H.grid.size) ?_, H.batch lift hA B⟩
  exact (H.grid.period_le (j := k.1) ha i.1.isLt).trans H.grid.span.rate

end
end SFM.Sparse
