module
public import SFM.RelativeGainCell

/-!
# The discrete field sufficient for a permutation probe

The report records the pair of tape choices, window and sampled atoms.
Intermediate oracle signs and ratio bits are visible to the policy.
The ordinary gain proof permits dropping these extra fields when using
the report to analyze movement. Only valid atom labels occur here.
-/

@[expose] public section
namespace SFM.LiveProgress.Frame.Windows
open Finset Interleave SampleGrid PressureAssembly Slab RelativeGain
open scoped Classical
noncomputable section

variable {α ι σ β Ω I W γ δ : Type*}
    [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
    [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Slab.Scale ι}
    {A : Frame D r t Ω} {B : A.Windows W} {h : A.Positive}
    [Fintype W] [DecidableEq W] {J : I → Type*} {S : ∀ i, A.Setting (J i)}
    {L : Side α ι W γ} {R : Side α ι W δ}
    {N : ℕ} {g : ℝ}
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]

/-- The geometric data required before choosing a sample. -/
structure ProbeLayout (B : A.Windows W) (h : A.Positive) (S : ∀ i, A.Setting (J i))
    (L : Side α ι W γ) (R : Side α ι W δ) (N : ℕ) (g : ℝ) : Prop where
  left : ∀ u, B.Orientation S (R.atoms u) L N g
  right : ∀ z, B.Orientation S (L.atoms z) R N g
  distinctL : ∀ z k, (L.atoms z k).Nodup
  distinctR : ∀ u k, (R.atoms u k).Nodup
  volume : ∀ o, 0 < (B.tables h).volume o

namespace ProbeLayout

abbrev Pick (L : Side α ι W γ) (R : Side α ι W δ) :=
  {a : (L.Draw × R.Draw) × W × ι × ι //
    a.2.2.1 ∈ L.atoms a.1.1 a.2.1 ∧ a.2.2.2 ∈ R.atoms a.1.2 a.2.1}

variable (C : B.ProbeLayout h S L R N g)

def recording : B.Recording h S L R (Pick L R) N g where
  left := C.left
  right := C.right
  distinctL := C.distinctL
  distinctR := C.distinctR
  volume := C.volume
  cellAt y := tagged D.A y.val.2.1 (B.pre y.val.2.1)
    (L.atoms y.val.1.1 y.val.2.1) (R.atoms y.val.1.2 y.val.2.1) y.val.2.2.1 y.val.2.2.2
  separate y := ((C.left y.val.1.2).separate y.val.2.1 y.val.1.1).mono
    (atom_subset_cover D.A y.property.1) (atom_subset_cover D.A y.property.2)
  data z u _ k i j y := if y.val = ((z, u), k, i, j) then 1 else 0
  nn := by intros; split <;> norm_num
  full := by
    intro z u _ k i hi j hj
    let a : Pick L R := ⟨((z,u), k, i, j), List.mem_toFinset.mp hi, List.mem_toFinset.mp hj⟩
    have he (y : Pick L R) : y.val = ((z,u), k, i, j) ↔ y = a :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [he, sum_ite_eq', mem_univ, ite_true]
  decode := by
    intro z u _ k i _ j _ y hy
    split at hy
    · rename_i he
      rw [he]
    · exact (hy rfl).elim

include C in
theorem exists_pick : Nonempty (Pick L R) := by
  obtain ⟨o, ho⟩ := Rows.nonempty A.ν
  let z : L.Draw := Classical.choice inferInstance
  let u : R.Draw := Classical.choice inferInstance
  have hsum := C.recording.total z u ⟨o,ho⟩
  obtain ⟨y, _, _⟩ := exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  exact ⟨y⟩

/-- Invalid reports get a fixed default, used only on the ordinary rows
outside the measured claim or on impossible paths. -/
def encode (z : L.Draw) (u : R.Draw) (k : W) (i j : ι) : Pick L R :=
  if hl : i ∈ L.atoms z k ∧ j ∈ R.atoms u k then ⟨((z,u), k, i, j), hl⟩
  else Classical.choice C.exists_pick

theorem picked (z : L.Draw) (u : R.Draw) (o : ↥A.ν.support)
    (k : W) {i j : ι} (hi : i ∈ (L.atoms z k).toFinset)
    (hj : j ∈ (R.atoms u k).toFinset) (f : Pick L R → ℝ) :
    ∑ y, C.recording.data z u o k i j y * f y = f (C.encode z u k i j) := by
  have hmem : i ∈ L.atoms z k ∧ j ∈ R.atoms u k :=
    ⟨List.mem_toFinset.mp hi, List.mem_toFinset.mp hj⟩
  have he (y : Pick L R) : y.val = ((z,u), k, i, j) ↔ y = C.encode z u k i j := by
    rw [encode, dite_eq_left hmem]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  simp only [recording, he, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

end ProbeLayout
end
end SFM.LiveProgress.Frame.Windows
