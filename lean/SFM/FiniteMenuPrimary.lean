module

public import SFM.FiniteMenuTrialScale
public import SFM.RepairLattice
public import SFM.BaseFieldPrimary

/-!
# Reading a primary fold from its actual paid addresses

For a fold on a uniform mesh, all profiles and all phases are measured
from the finitely many crossed masks. Divide out one mesh width. Each
cell then has integral weight one, and a profile value has weight twice
the number of cells in the window. A single prechosen menu covers every
smaller mesh, projection, rank vector and active field.
-/

@[expose] public section
namespace SFM.FiniteMenu.Trial

open Finset Kernels SlabSlack BaseField Widths Folds
open scoped Classical
noncomputable section

variable {Q α : Type} [Fintype Q] [Fintype α] [DecidableEq α]
  {C : Finset ℚ} {R : Finset ℝ} {a δ : ℝ} {n m N d : ℕ} {G : Finset (Form Q)}
  {h : List Q}

def primaryInputs (Q : Type) [Fintype Q] (N : ℕ) := Repair.profileStock Q (2*N+1) (N+1)

def primaryMenu (Q : Type) [Fintype Q] (N d : ℕ) := menuForms (primaryInputs Q N) ∅ d

variable (q φ : α → ℝ) (proj : Finset α → Q)

def doubled (n : ℕ) (t : ℝ) : Form Q :=
  Repair.mixed proj (upperSet (q + φ) t) (upperSet (q - φ) t) (2*n)

theorem doubled_mem (hn : n ≤ N) (t : ℝ) : doubled q φ proj n t ∈ primaryInputs Q N := by
  let A := fun _ : Unit => upperSet (q + φ) t
  let B := fun _ : Unit => upperSet (q - φ) t
  exact mass_mem (Repair.profile_mem proj A B (fun _ => 2*n)
    (K := 2*N+1) (N := N+1) (fun _ => by omega) (by simp)) ()

theorem integral_mem (hn : n ≤ N) (a δ : ℝ) :
    Repair.meshTotal q φ proj a δ n ∈ primaryInputs Q N := by
  let A := fun i : Fin n => upperSet (q + φ) (tick a δ (i.val + 1))
  let B := fun i : Fin n => upperSet (q - φ) (tick a δ (i.val + 1))
  exact total_mem (Repair.profile_mem proj A B (fun _ => 1) (K := 2*N+1)
    (N := N+1) (fun _ => by omega) (by rw [Fintype.card_fin]; omega)) univ

theorem doubled_eval (hm : Mesh R a δ n) (w : Q → ℝ) (off t : ℝ) :
    (doubled q φ proj n t).eval w =
      2 * (tick a δ n - a) * profile (fun A => w (proj A) - off) q φ t / δ := by
  rw [doubled, Repair.mixed_eval _ _ _ _ _ off, tick, add_sub_cancel_left,
    Nat.cast_mul, Nat.cast_ofNat, Folds.profile, eq_div_iff hm.pos.ne']
  ring

theorem measured_primary (hm : Mesh R a δ n) (ha : a ∈ R) (hb : tick a δ n ∈ R)
    (hab : a < tick a δ n) (hm' : 0 < m)
    (w : Q → ℝ) (off : ℝ) (hf : IsSubmodular (fun A => w (proj A) - off))
    (hp : 0 < sweep R a (tick a δ n) (profile (fun A => w (proj A) - off) q φ)) :
    Represents (joint (thresholdLaw ha hb hab) (shifts hm'))
      (Repair.meshTotal q φ proj a δ n) (fun z => doubled q φ proj n z.1) w
      (rescale (primary hf q φ ha hb hab hm' hp) hm.pos) := by
  refine ⟨rfl, ?_, fun t _ => ?_⟩
  · change _ = sweep R a (tick a δ n) _ / δ
    rw [eq_div_iff hm.pos.ne', mul_comm]
    exact Repair.meshTotal_eval q φ proj hm w off
  · rw [rescale_twice]
    exact doubled_eval q φ proj hm w off t.1

variable [DecidableEq Q]

/-- Before any posterior or oracle table is fixed, the signs determine
the exact law of the public trial on every positive-mass branch. -/
theorem primary_draw (hm : Mesh R a δ n) (ha : a ∈ R) (hb : tick a δ n ∈ R)
    (hab : a < tick a δ n) (hm' : 0 < m) (hn : n ≤ N) (hd : 2 * n ≤ 2 ^ d)
    (hg : primaryMenu Q N d ⊆ G) (paid : Repair.primary q φ proj ⊆ h.toFinset) :
    ∃ read : Menu.Signs ↥G → SlabSlack.Law (ℝ × Fin m),
      ∀ (w : Q → ℝ) (off : ℝ) (hf : IsSubmodular (fun A => w (proj A) - off))
        (hp : 0 < sweep R a (tick a δ n) (profile (fun A => w (proj A) - off) q φ)),
        read (observe G w h) = (primary hf q φ ha hb hab hm' hp).publicDraw
          (primary_covers hf q φ ha hb hab hm' hp (Repair.mesh_covers hm hd)) := by
  let μ := joint (thresholdLaw ha hb hab) (shifts hm')
  let Z := fun z : ℝ × Fin m => doubled q φ proj n z.1
  have hz (t) (_ : t ∈ μ.support) : Z t ∈ primaryInputs Q N := doubled_mem q φ proj hn t.1
  have sz (t) (_ : t ∈ μ.support) : (Z t).Supported h :=
    Repair.primary_supported q φ proj paid t.1 (2*n)
  obtain ⟨read,hr⟩ := read_public hg (integral_mem q φ proj hn a δ) hz
    (Repair.meshTotal_paid q φ proj a δ n paid) sz
  refine ⟨read, fun w off hf hp => ?_⟩
  have cov := primary_covers hf q φ ha hb hab hm' hp (Repair.mesh_covers hm hd)
  exact (hr w _ (measured_primary q φ proj hm ha hb hab hm' w off hf hp)
    (rescale_covers _ hm.pos cov)).trans (rescale_draw _ hm.pos cov)

end
end SFM.FiniteMenu.Trial
