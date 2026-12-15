module

public import SFM.LiveProgressReset
public import SFM.BaseFieldPullback

/-!
# A common integration grid for primary directions

All center coordinates lie in the unit interval. Every signed mask
and every endpoint of a nonempty enlarged window lies between minus
four and four. A half-tick refinement of the reset grid therefore
suffices for all folds. Splitting at these points uses the original
mask addresses.
-/

@[expose] public section
namespace SFM.FilterMesh
open Finset Folds Widths Repair BaseField BaseField.Windows
open scoped Classical
noncomputable section

def step (d : ℕ) := Dyadic.unit d / 2
def ticks (d : ℕ) := 16 * Dyadic.size d
def points (d : ℕ) := (range (ticks d + 1)).image (tick (-4) (step d))
def grids (N d : ℕ) : Grids N d := fun _ _ _ => points d

variable {d n N : ℕ} {s : Budget.Scale}

theorem step_pos (d : ℕ) : 0 < step d := half_pos (Dyadic.unit_pos _)

theorem ticks_le (ha : s.n = (n : ℝ)) (hd : Dyadic.Good s d) : ticks d ≤ n^2 := by
  have h := mul_le_mul_of_nonneg_left hd.lower (Nat.cast_nonneg (α := ℝ) (Dyadic.size d))
  rw [Dyadic.size_unit] at h
  have hu : (Dyadic.size d : ℝ) ≤ s.p 32000384 := by
    apply le_of_mul_le_mul_right _ (s.positive (-32000384))
    rw [s.mul,show (32000384 : ℤ) + -32000384 = 0 by decide,s.pzero]
    exact h
  have he : s.p 64000000 = (n : ℝ)^2 := by rw [← ha,sq,← s.unit,s.mul]; rfl
  have hb : 16 * (Dyadic.size d : ℝ) ≤ (n : ℝ)^2 := by
    linarith only [hu,he,s.nn 32000384,s.step_le (show (32000384 : ℤ) < 64000000 by decide)]
  unfold ticks
  exact_mod_cast hb

theorem mesh (d : ℕ) : Mesh (points d) (-4) (step d) (ticks d) := by
  refine Mesh.of_points (step_pos d) (fun i hi => mem_image_of_mem _
    (mem_range.mpr (Nat.lt_succ_of_le hi))) ?_
  intro x hx _ _
  obtain ⟨i,_,hi⟩ := mem_image.mp hx
  exact ⟨i,hi⟩

theorem last (d : ℕ) : tick (-4) (step d) (ticks d) = 4 := by
  rw [tick,step,ticks,Nat.cast_mul]
  push_cast
  linarith only [Dyadic.size_unit d]

theorem limits {x : ℝ} (hx : x ∈ points d) : -4 ≤ x ∧ x ≤ 4 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hm := (tick_increasing (-4) (step_pos d)).monotone
  exact ⟨(tick_zero _ _).symm.le.trans (hm (Nat.zero_le i)),
    (hm (Nat.le_of_lt_succ (mem_range.mp hi))).trans_eq (last _)⟩

theorem contains {x : ℝ} (hx : aligned 0 (step d) x) (hl : -4 ≤ x) (hu : x ≤ 4) :
    x ∈ points d := by
  have ha : aligned 0 (step d) (-4) := by
    refine ⟨-8 * (Dyadic.size d : ℤ),?_⟩
    rw [step]
    push_cast
    linarith only [Dyadic.size_unit d]
  obtain ⟨i,hi⟩ := aligned.tick (step_pos d) ha hx hl
  have hb : i ≤ ticks d :=
    (tick_increasing _ (step_pos d)).le_iff_le.mp (hi.trans_le (hu.trans_eq (last d).symm))
  exact hi ▸ (mesh d).points i hb

theorem size_height (u : Direction N d) :
    height (Dyadic.unit d) u ≤ 2 := by
  have hp : u.1.val - u.2.2.val ≤ d :=
    (Nat.sub_le _ _).trans (Nat.le_of_lt_succ u.1.isLt)
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp
  have he : (2 : ℝ)^d * Dyadic.unit d = 1 := by
    simpa only [Dyadic.size,Nat.cast_pow,Nat.cast_ofNat] using Dyadic.size_unit d
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hh
    (Dyadic.unit_pos d).le).trans_eq he) zero_le_two).trans_eq (mul_one _)

theorem scale_tick (u : Direction N d) (j : ℤ) :
    aligned 0 (step d) (j * height (Dyadic.unit d) u) := by
  refine ⟨4 * j * 2^(u.1.val-u.2.2.val),?_⟩
  rw [step,height,BaseField.span]
  push_cast
  ring

theorem endpoints (u : Direction N d) (j : ℤ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hin : inside (height (Dyadic.unit d) u) j x) :
    lo (height (Dyadic.unit d) u) j ∈ points d ∧
    hi (height (Dyadic.unit d) u) j ∈ points d := by
  let h := height (Dyadic.unit d) u
  have hp : 0 < h := height_pos (Dyadic.unit_pos d) u
  have hu : h ≤ 2 := size_height u
  have he : hi h j = lo h j + h := by rw [hi,lo]; ring
  have hh : aligned 0 (step d) (hi h j) := by
    rw [hi,← Int.cast_one (R := ℝ),← Int.cast_add]
    exact scale_tick u _
  change lo h j - h/4 ≤ x ∧ x < hi h j + h/4 at hin
  change lo h j ∈ points d ∧ hi h j ∈ points d
  refine ⟨contains (scale_tick u j) ?_ ?_,contains hh ?_ ?_⟩ <;>
    linarith only [hx,hx',hin.1,hin.2,hp,hu,he]

theorem half_tick {x : ℝ} (hx : aligned 0 (Dyadic.unit d) x) :
    aligned 0 (step d) x := by
  obtain ⟨k,hk⟩ := hx
  refine ⟨2*k,?_⟩
  rw [step,hk]
  push_cast
  ring

theorem first_gap (d : ℕ) : levelGap (points d) (-4) = 0 := by
  unfold levelGap
  apply dite_eq_right
  rintro ⟨x,hx⟩
  exact (mem_filter.mp hx).2.not_ge (limits (mem_filter.mp hx).1).1

theorem gap_eq {y : ℝ} (hy : y ∈ points d) (hl : -4 < y) :
    levelGap (points d) y = step d :=
  mesh_gap (mesh d) hy hl ((limits hy).2.trans_eq (last d).symm)

theorem covers (u : Direction N d) {y : ℝ} (hy : y ∈ points d) (hl : -4 < y) :
    2 * height (Dyadic.unit d) u ≤ (2:ℝ)^(d+3) * levelGap (points d) y := by
  have he : (2:ℝ)^d * Dyadic.unit d = 1 := by
    simpa only [Dyadic.size,Nat.cast_pow,Nat.cast_ofNat] using Dyadic.size_unit d
  rw [gap_eq hy hl,step,pow_add]
  linarith only [size_height u,he]

theorem sweep_all (d : ℕ) (f : ℝ → ℝ) :
    sweep (points d) (-4) (tick (-4) (step d) (ticks d)) f =
      ∑ y ∈ points d, levelGap (points d) y * f y := by
  rw [last]
  apply sum_subset (filter_subset _ _)
  intro y hy hn
  have he : y = -4 := le_antisymm (le_of_not_gt fun h =>
    hn (mem_filter.mpr ⟨hy,h,(limits hy).2⟩)) (limits hy).1
  rw [he,first_gap,zero_mul]

end
end SFM.FilterMesh
