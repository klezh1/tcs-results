module
public import SFM.FilterPilotBatch
public import SFM.FilterPilotQuality
public import SFM.FilterMeshMasks

/-!
# Primary pilot on the current retained layout

The number of phase letters is uniform over the bank, including
folds of tiny height. The query-independent code count for a trial
word is consequently bounded by the same power at every window.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot
open Widths Folds FiniteMenu
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (v : Direction (Fintype.card V) d)

include R in
omit [Fintype α] [DecidableEq α] in
theorem pilot_phases : phases d ≤ n^6 := by
  have hh := Nat.pow_le_pow_left (ticks_le R.size R.tick) 3
  rw [ticks,mul_pow,← pow_mul] at hh
  exact (Nat.mul_le_mul_right _ (by decide : 32 ≤ 16^3)).trans hh

include R in
omit [Fintype α] [DecidableEq α] in
theorem pilot_codes (r : ℕ) : (FilterMesh.count v * phases d)^r ≤ (n^8)^r := by
  have hh := Nat.mul_le_mul ((count_le v).trans (ticks_le R.size R.tick)) R.pilot_phases
  rw [← pow_add] at hh
  exact Nat.pow_le_pow_left hh r

theorem pilot_batch (hA : 0 < A) :
    Sparse.Batch (phases d) (slots d A) (FilterPilot.start v) (spacing v A) (pitch v A)
      P.layout.q (R.base P) :=
  batch v hA (fun i => ⟨⟨P.layout.lo i,P.layout.hi i⟩,R.aligned_q P i⟩)
    (fun u i => ⟨(Reset.bound P R.bank (plateau_pos d).le (plateau_lt d) u i).trans
      (by norm_num),R.aligned_base P u i⟩)

variable {j : ℤ} {f : Finset P.Index → ℝ} {r b K : ℕ}

theorem pilot_quality (hA : 0 < A) (C : Cell v j) (hf : IsSubmodular f)
    {g : Region (width v) j P.layout.q → ℝ}
    (hg : IsBase (FilterPilot.localTable (width v) j P.layout.q f) g)
    (hq : lovasz (FilterPilot.localTable (width v) j P.layout.q f) (P.layout.q ∘ labels (width v) j P.layout.q) =
      ∑ i, (P.layout.q ∘ labels (width v) j P.layout.q) i * g i)
    (hlt : lo (width v) j < hi (width v) j)
    (hp : 0 < sweep (points d) (lo (width v) j) (hi (width v) j)
      (Folds.profile f P.layout.q (pull R.bank (plateau d) (lift P) v)))
    (D : PublicDraw (Fin r → ℝ × Fin (phases d)) K)
    (hd : (BaseField.primary hf P.layout.q (pull R.bank (plateau d) (lift P) v)
      C.left C.right hlt (phases_pos d) hp).Covers b)
    (hD : D.abstractLaw = trials ((BaseField.primary hf P.layout.q (pull R.bank (plateau d) (lift P) v)
      C.left C.right hlt (phases_pos d) hp).publicDraw hd) r) :
    let φ := pull R.bank (plateau d) (lift P) v
    Trial.Quality D (BaseField.primary hf P.layout.q φ C.left C.right hlt (phases_pos d) hp) b
      (charge (width v) j P.layout.q f g φ (R.base P) (slots d A)
        (FilterPilot.start v) (spacing v A) (pitch v A)) (4 * budget (width v) j P.layout.q f (R.base P)) :=
  FilterPilot.quality R.bank (lift P) H.q v (plateau_pos d).le (plateau_lt d)
    (Repair.Dyadic.unit_pos d) (R.pilot_batch P v hA) hf rfl hg hq (R.mesh_grid P v)
    C.left C.right hlt hp D hd hD

end
end SFM.LiveProgress.Reset.Design
