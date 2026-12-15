module

public import SFM.FilterMesh
public import SFM.LiveProgressMeasure
public import SFM.FilterWindows

/-!
# Signed masks and the small-window certificate at a live visit

The original bank is pulled back to the current atoms. Both signs
land on the same half-tick lattice. Whenever a profile is positive,
an atom in the enlarged cell witnesses that both endpoints already
belong to the lattice.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate RelativeGain BaseField BaseField.Windows
open Folds Widths FilterMesh
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)

theorem mesh_grid (v : Direction (Fintype.card V) d) :
    Grid (grid (FilterMesh.grids (Fintype.card V) d) v) P.layout.q
      (pull R.bank (plateau d) (lift P) v) := by
  let φ := pull R.bank (plateau d) (lift P) v
  have a (i) : Repair.aligned 0 (step d) (P.layout.q i) :=
    half_tick (Reset.aligned P R.mesh i)
  have b (i) : Repair.aligned 0 (step d) (φ i) := by
    have hb := (R.bank v.1).raw_range (span_pos (Repair.Dyadic.unit_pos d) _).le v.2.1 (lift P i)
    exact offset_lattice (plateau_pos _).le (plateau_lt _) (Repair.Dyadic.unit_pos d)
      hb.1 hb.2 (Nat.le_of_lt_succ v.2.2.isLt)
  have c (i) : |φ i| ≤ 2/4 :=
    (pull_bound R.bank (lift P) (plateau_pos _).le (plateau_lt _)
      (Repair.Dyadic.unit_pos d) v i).trans (div_le_div_of_nonneg_right (size_height v) (by norm_num))
  refine ⟨⟨_,(FilterMesh.mesh d).points 0 (Nat.zero_le _)⟩,fun i => contains ((a i).plus (b i)) ?_ ?_,
    fun i => contains ((a i).minus (b i)) ?_ ?_⟩ <;>
    linarith only [(abs_le.mp (c i)).1,(abs_le.mp (c i)).2,P.layout.lo i,P.layout.hi i]

theorem mesh_ends (f : Finset P.Index → ℝ)
    (v : Direction (Fintype.card V) d) (j : ℤ)
    (hp : 0 < sweep (points d) (lo (Windows.height (Repair.Dyadic.unit d) v) j)
      (hi (Windows.height (Repair.Dyadic.unit d) v) j)
      (Folds.profile f P.layout.q (pull R.bank (plateau d) (lift P) v))) :
    lo (Windows.height (Repair.Dyadic.unit d) v) j ∈ points d ∧
    hi (Windows.height (Repair.Dyadic.unit d) v) j ∈ points d := by
  obtain ⟨i,hi⟩ := occupied (pull_bound R.bank (lift P) (plateau_pos d).le
    (plateau_lt d) (Repair.Dyadic.unit_pos d) v) hp
  exact endpoints v j (P.layout.lo i) (P.layout.hi i) hi

theorem mesh_short (f : Finset P.Index → ℝ)
    (w : Index (Repair.Dyadic.unit d) (FilterMesh.grids (Fintype.card V) d))
    (hp : 0 < piece P.layout.q (FilterMesh.grids (Fintype.card V) d) f
      (pull R.bank (plateau d) (lift P)) w)
    (ho : Current.Active.omitted (H := H) (Windows.height (Repair.Dyadic.unit d) w.1) w.2) :
    Short P.layout (fun z => H.center z) (s.p (-32000000)) (2*s.p (-32000000))
      (grid (FilterMesh.grids (Fintype.card V) d) w.1) w.2 (Windows.height (Repair.Dyadic.unit d) w.1) := by
  obtain ⟨hl,hu⟩ := R.mesh_ends P f w.1 w.2 hp
  exact P.omitted_short ho hl hu

end
end SFM.LiveProgress.Reset.Design
