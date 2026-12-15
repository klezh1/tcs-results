module

public import SFM.RepairPrimary

/-!
# Exact totals and primary sampling at zero extra query cost

The mesh can have many empty cells. All crossings that matter for
measurement have already been read. Repeating a weight in the ratio
menu incurs no extra value query.
-/

@[expose] public section
namespace SFM.Repair

open Finset Kernels FiniteMenu Folds Widths
open scoped Classical
noncomputable section

variable {R : Finset ℝ} {a ζ : ℝ} {n m : ℕ}

theorem mesh_cell (hm : Mesh R a ζ n) {i : ℕ} (hi : i < n) (g : ℝ → ℝ) :
    sweep R (tick a ζ i) (tick a ζ (i+1)) g = ζ * g (tick a ζ (i+1)) := by
  let t := tick a ζ (i+1)
  calc
    _ = sweep R (tick a ζ i) t (fun _ => g t) := by
      unfold sweep
      apply sum_congr rfl
      intro y hy
      obtain ⟨hy, hu, hv⟩ := mem_filter.mp hy
      rw [le_antisymm hv (hm.cells i hi y hy hu)]
    _ = _ := by
      rw [sweep_const (hm.points _ hi.le) (hm.points _ hi)
        ((tick_increasing a hm.pos).monotone (Nat.le_succ i))]
      dsimp only [t, tick]
      push_cast
      ring

theorem mesh_sweep (hm : Mesh R a ζ n) (g : ℝ → ℝ) :
    sweep R a (tick a ζ n) g = ∑ i : Fin n, ζ * g (tick a ζ (i.val+1)) := by
  have he (j : ℕ) (hj : j ≤ n) :
      sweep R a (tick a ζ j) g = ∑ i ∈ range j, ζ * g (tick a ζ (i+1)) := by
    induction j with
    | zero => simp only [tick_zero, sweep_self, range_zero, sum_empty]
    | succ j ih =>
      have hmj : tick a ζ j ≤ tick a ζ (j+1) :=
        (tick_increasing a hm.pos).monotone (Nat.le_succ _)
      have ha : a ≤ tick a ζ j := by
        simpa using (tick_increasing a hm.pos).monotone (Nat.zero_le j)
      rw [sweep_add R ha hmj, ih (by omega), mesh_cell hm hj, sum_range_succ]
  exact (he n le_rfl).trans (Fin.sum_univ_eq_sum_range
    (fun i => ζ * g (tick a ζ (i+1))) n).symm

variable {α Q : Type} [Fintype α] [DecidableEq α] (q φ : α → ℝ) (proj : Finset α → Q)

def tickForm (a ζ : ℝ) (n : ℕ) (i : Fin n) : Form Q :=
  mixed proj (upperSet (q + φ) (tick a ζ (i.val+1)))
    (upperSet (q - φ) (tick a ζ (i.val+1))) 1

def meshTotal (a ζ : ℝ) (n : ℕ) := totalForm (tickForm q φ proj a ζ n) univ

theorem meshTotal_mem [Fintype Q] (a ζ : ℝ) (n : ℕ) :
    meshTotal q φ proj a ζ n ∈ profileStock Q 1 n := by
  apply total_mem
  exact profile_mem proj (fun i : Fin n => upperSet (q + φ) (tick a ζ (i.val+1)))
    (fun i => upperSet (q - φ) (tick a ζ (i.val+1))) (fun _ => 1)
    (fun _ => le_rfl) (by simp)

theorem meshTotal_paid [DecidableEq Q] (a ζ : ℝ) (n : ℕ) {h : List Q}
    (paid : primary q φ proj ⊆ h.toFinset) :
    (meshTotal q φ proj a ζ n).Supported h :=
  total_supported (f := tickForm q φ proj a ζ n) (fun i => primary_supported q φ proj paid
    (tick a ζ (i.val+1)) 1) univ

theorem meshTotal_eval [Fintype Q] (hm : Mesh R a ζ n) (w : Q → ℝ) (off : ℝ) :
    ζ * (meshTotal q φ proj a ζ n).eval w =
      sweep R a (tick a ζ n) (profile (fun A => w (proj A) - off) q φ) := by
  rw [meshTotal, eval_total, mul_sum, mesh_sweep hm]
  refine sum_congr rfl fun i _ => ?_
  rw [tickForm, mixed_eval _ _ _ _ _ off, Nat.cast_one, one_mul]
  rfl

theorem mesh_choice [DecidableEq Q] [Fintype Q] (hm : Mesh R a ζ n)
    {F : Finset (Form Q)} (hf : profileStock Q 1 n ⊆ F)
    {h : List Q} (paid : primary q φ proj ⊆ h.toFinset) :
    ∃ p : Policy Q (Menu.Signs ↥F) (Option (Fin n)) (menu F).Label h 0 (Fintype.card (Fin n)),
      ∀ (w : Q → ℝ) (off : ℝ), IsSubmodular (fun A => w (proj A) - off) →
        ∀ g : Option (Fin n) → ℝ,
          let G := profile (fun A => w (proj A) - off) q φ
          let b := sweep R a (tick a ζ n) G
          Simulation.payoff (menu F) w g p =
            if 0 < b then (∑ i : Fin n, ζ * G (tick a ζ (i.val+1)) * g (some i)) / b
            else g none := by
  let t := fun i : Fin n => tick a ζ (i.val+1)
  obtain ⟨p, hp⟩ := primary_choice q φ proj t (fun _ => 1)
    (fun _ => le_rfl) (by simp) hf paid
  refine ⟨p, ?_⟩
  intro w off hw g
  let G := profile (fun A => w (proj A) - off) q φ
  refine (hp w off hw g).trans ?_
  simp only [Nat.cast_one, one_mul, mesh_sweep hm]
  exact rescale_choice (G ∘ t) g ζ hm.pos

end
end SFM.Repair
