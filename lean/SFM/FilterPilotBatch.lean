module
public import SFM.FilterMeshCell
public import SFM.SparseBatchBuild
public import SFM.LiveProgressLattice

/-!
# The public phase count of the primary pilot

The largest height dictates a single number of possible phases.
At smaller heights, subdividing the aligned threshold mesh further
keeps the same phase alphabet. All fields of a pilot share a phase.
-/

@[expose] public section
namespace SFM.FilterPilot
open Finset BaseField BaseField.Windows FilterMesh LiveProgress.Reset
open Repair.Dyadic
noncomputable section

variable {N d A : ℕ}

def phases (d : ℕ) := 32 * size d ^ 3
def slots (d A : ℕ) := 24 * size d * A

theorem phases_pos (d : ℕ) : 0 < phases d := Nat.mul_pos (by decide) (pow_pos (size_pos d) _)

def start (v : Direction N d) := Sparse.origin (size d) (width v)
def pitch (v : Direction N d) (A : ℕ) := width v / A
def spacing (v : Direction N d) (A : ℕ) := pitch v A / phases d

theorem pitch_pos (v : Direction N d) (hA : 0 < A) : 0 < pitch v A :=
  div_pos (width_pos v) (Nat.cast_pos.mpr hA)

theorem pitch_le (v : Direction N d) (hA : 0 < A) : pitch v A ≤ width v :=
  div_le_self (width_pos v).le (Nat.one_le_cast.mpr hA)

theorem ratio (v : Direction N d) (A : ℕ) : width v / pitch v A = A := by
  rw [pitch,div_div_eq_mul_div,mul_div_cancel_left₀ _ (width_pos v).ne']

private def coarse (v : Direction N d) := 32 * size d ^ 2 * 2^(v.1.val - v.2.2.val)
private def extra (v : Direction N d) := 2^(d - (v.1.val - v.2.2.val))

private theorem coarse_count (v : Direction N d) : coarse v * extra v = phases d := by
  have hv := (Nat.sub_le v.1.val v.2.2.val).trans (Nat.le_of_lt_succ v.1.isLt)
  rw [coarse,extra,mul_assoc,← pow_add,Nat.add_sub_of_le hv,phases,pow_succ,mul_assoc]
  rfl

private theorem coarse_width (v : Direction N d) : width v = (coarse v : ℝ) * meshSize d := by
  rw [width,height,BaseField.span,coarse,meshSize]
  push_cast
  calc
    _ = 2 * (2 ^ (v.1.val - v.2.2.val) * unit d) * (1:ℝ)^2 := by ring
    _ = _ := by rw [← size_unit d];ring

theorem covers (v : Direction N d) : 1 ≤ (size d : ℝ) * width v := by
  rw [width,height,BaseField.span,← mul_assoc,mul_right_comm, ← mul_assoc,mul_right_comm (size d : ℝ),size_unit]
  have h := one_le_pow₀ (n := v.1.val - v.2.2.val) (by norm_num : (1:ℝ) ≤ 2)
  linarith only [h]

variable {ι Z : Type} [Fintype ι] [Fintype Z] {q : ι → ℝ} {z : Z → ι → ℝ}

theorem batch (v : Direction N d) (hA : 0 < A)
    (hq : ∀ i, (0 ≤ q i ∧ q i ≤ 1) ∧ Repair.aligned 0 (meshSize d) (q i))
    (hz : ∀ k i, |z k i| ≤ 8 ∧ Repair.aligned 0 (meshSize d) (z k i)) :
    Sparse.Batch (phases d) (slots d A) (start v) (spacing v A) (pitch v A) q z := by
  have hx : 0 < extra v := pow_pos (by decide) _
  have B := Sparse.lattice_batch hA hx (mesh_pos d) (width_pos v) (coarse_width v)
    (covers v) hq (fun k i => ⟨(hz k i).1,Sparse.refine_tick (hz k i).2 hx⟩)
  rw [coarse_count] at B
  have he : spacing v A = meshSize d / extra v / A := by
    change width v / A / phases d = _
    rw [B.pitch,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr B.phases).ne']
  rw [he]
  exact B

end
end SFM.FilterPilot
