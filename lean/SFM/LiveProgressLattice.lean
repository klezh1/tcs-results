module

public import SFM.LiveProgressDesign

/-!
# A common lattice for all signed masks

The factor sixteen accommodates the positional coordinate. The square
refinement makes the auxiliary rounding error at most the inverse cube
of the ambient size without any divisibility condition on that size.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset
open Finset CenterUpdate BaseField Repair
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  [Fintype α] [DecidableEq α]

theorem refine_position {x : ℝ} (h : Repair.aligned 0 (Dyadic.unit d) x) :
    Repair.aligned 0 (meshSize d) (x / 16) := by
  obtain ⟨m,he⟩ := h
  refine ⟨m * (Dyadic.size d : ℤ) ^ 2, ?_⟩
  rw [he, meshSize]
  push_cast
  calc
    _ = (m : ℝ) * Dyadic.unit d / 16 * (1:ℝ)^2 := by ring
    _ = _ := by rw [← Dyadic.size_unit d]; ring

theorem refine_value {x : ℝ} (h : Repair.aligned 0 (Dyadic.unit d) x) :
    Repair.aligned 0 (meshSize d) x := by
  obtain ⟨m,he⟩ := refine_position h
  refine ⟨16*m, ?_⟩
  push_cast
  linarith only [he]

namespace Design
variable (R : Design H k n d) (P : H.Active α)

include R in
theorem aligned_q (i : P.Index) : Repair.aligned 0 (meshSize d) (P.layout.q i) :=
  refine_value (Reset.aligned P R.mesh i)

theorem aligned_base (u : Core V d) (i : P.Index) :
    Repair.aligned 0 (meshSize d) (R.base P u i) := by
  rcases u with _ | ⟨j,u⟩
  · exact refine_position (Reset.aligned P R.mesh i)
  have hr := (R.bank j).raw_range (span_pos (Dyadic.unit_pos d) _).le u (P.mark i)
  obtain ⟨m,_,he⟩ := ramp_lattice (plateau_pos d).le (plateau_lt d)
    (Dyadic.unit_pos d) hr.1 hr.2
  apply refine_value
  exact ⟨m, by rw [zero_add, Int.cast_natCast]; exact he⟩

theorem aligned (a : Core V d ⊕ Sparse.Slot (Fintype.card V)) (i : P.Index) :
    Repair.aligned 0 (meshSize d) (R.both P a i) := by
  cases a with
  | inl u => exact R.aligned_base P u i
  | inr u =>
    obtain ⟨m,he⟩ := R.net.mesh u (P.mark i)
    exact ⟨m, by rw [zero_add, mul_comm]; exact he⟩

theorem bounded (a : Core V d ⊕ Sparse.Slot (Fintype.card V)) (i : P.Index) :
    |R.both P a i| ≤ 1 := by
  cases a with
  | inl u => exact bound P R.bank (plateau_pos _).le (plateau_lt _) u i
  | inr u =>
    exact R.net.range H.reset.raw_le (s.nn _) (s.mono (by decide))
      (mesh_bound R.tick) u (P.mark i)

end Design
end
end SFM.LiveProgress.Reset
