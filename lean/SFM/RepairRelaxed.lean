module

public import SFM.RepairJointBudget

/-!
# Reset pricing when every small carrier label is exposed

An extremely small carrier can use all its labels as primary marks.
The proof transfers these extra windows into the slack at the
sparse-window scale, so the same overall exponent suffices.
-/

@[expose] public section
namespace SFM.Repair

open Budget
noncomputable section

variable {s : Scale} {P : ℕ} {u : Reset}

def Relaxed (s : Scale) (P : ℕ) (u : Reset) : Prop :=
  Fits s P { u with marks := 0 } ∧ (u.marks : ℝ) ≤ s.p 2944000

theorem Fits.relaxed (h : Fits s P u) : Relaxed s P u :=
  ⟨⟨h.moved,by change ((0:ℕ):ℝ) ≤ _; rw [Nat.cast_zero]; exact s.nn _,
    h.jump,h.primary,h.sparse,h.large,h.factor⟩,
    h.marks.trans (s.mono (by decide))⟩

private def consolidate (u : Reset) :=
  { u with
    moved := max u.moved u.marks
    marks := 0
    sparse := u.sparse + (u.jump + 5*u.primary) * u.factor^2 }

private theorem consolidate_price (u : Reset) (P : ℕ) :
    u.bill P ≤ (consolidate u).bill P := by
  let v := { u with moved := max u.moved u.marks, marks := max u.moved u.marks }
  have h₁ : u.moved ≤ v.moved := le_max_left _ _
  have h₂ : u.marks ≤ v.marks := le_max_right _ _
  have hv : u.bill P ≤ v.bill P := by
    unfold Reset.bill
    gcongr
  refine hv.trans ?_
  unfold Reset.bill v consolidate
  ring_nf
  omega

theorem Relaxed.sparse_reserve (hf : Relaxed s P u)
    (ho : 64 * (((2*P : ℕ) : ℝ))^4 ≤ s.p 1) (hp : 1 ≤ P) :
    (((u.jump + 5*u.primary) * u.factor^2 : ℕ) : ℝ) ≤ P * s.p 21333718 := by
  have h₁ : 1 ≤ (P:ℝ) := by exact_mod_cast hp
  have h₂ : 6 * (P:ℝ)^2 ≤ s.p 1 := by
    push_cast at ho
    have he := pow_le_pow_right₀ h₁ (show 2 ≤ 4 by decide)
    linarith only [ho,he,sq_nonneg (P:ℝ)]
  have hj : (u.jump:ℝ) + 1 ≤ P * s.p 640384 := hf.1.jump
  have hw : (u.primary:ℝ) ≤ P * s.p 16128448 := hf.1.primary
  have ht := hj.trans (mul_le_mul_of_nonneg_left
    (s.mono (show (640384:ℤ) ≤ 16128448 by decide)) (Nat.cast_nonneg _))
  have h₃ : (u.jump:ℝ) + 5 * u.primary ≤ 6 * P * s.p 16128448 := by
    linarith only [hw,ht]
  have ha : (u.factor:ℝ) ≤ P * s.p 64 := hf.1.factor
  push_cast
  refine (mul_le_mul h₃ (pow_le_pow_left₀ (Nat.cast_nonneg _) ha 2)
    (sq_nonneg _) (mul_nonneg (by positivity) (s.nn _))).trans ?_
  rw [show 6 * (P : ℝ) * s.p 16128448 * (P * s.p 64)^2 =
    P * (6 * (P:ℝ)^2 * (s.p 16128448 * s.p 64 * s.p 64)) by ring,
    s.mul,s.mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  apply (mul_le_mul_of_nonneg_right h₂ (s.nn _)).trans
  rw [s.mul]
  exact s.mono (by decide)

private theorem consolidate_fits (hf : Relaxed s P u)
    (ho : 64 * (((2*P : ℕ) : ℝ))^4 ≤ s.p 1) (hp : 1 ≤ P) :
    Fits s (2*P) (consolidate u).padded := by
  have hm : ((max u.moved u.marks : ℕ):ℝ) ≤ s.p 2944000 := by
    rw [Nat.cast_max]; exact max_le hf.1.moved hf.2
  have h : Fits s P { u with moved := max u.moved u.marks, marks := 0 } :=
    ⟨hm,hf.1.marks,hf.1.jump,hf.1.primary,hf.1.sparse,hf.1.large,hf.1.factor⟩
  have h' := h.padded hp
  refine ⟨h'.moved,h'.marks,h'.jump,h'.primary,?_,h'.large,h'.factor⟩
  change ((u.sparse + _ : ℕ) : ℝ) ≤ _
  rw [Nat.cast_add]
  refine (add_le_add (show (u.sparse:ℝ) ≤ _ from hf.1.sparse)
    (hf.sparse_reserve ho hp)).trans_eq ?_
  push_cast
  ring

theorem relaxed_reset (hp : 1 ≤ P) (ho : 64 * (((2*P : ℕ) : ℝ))^4 ≤ s.p 1)
    (hf : Relaxed s P u) {x y : ℕ} (hx : x ≤ u.bill P)
    (hy : y ≤ (u.moved * (u.jump + 1)+1)*P) :
    ((x+y : ℕ) : ℝ) ≤ s.p 1 * s.p 24277718 := by
  have hm : u.moved ≤ (consolidate u).moved := le_max_left _ _
  have hy' : y ≤ ((consolidate u).moved * ((consolidate u).jump + 1)+1)*P :=
    hy.trans (Nat.mul_le_mul_right P (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _))
  have h := (Nat.add_le_add (hx.trans (consolidate_price _ _)) hy').trans (more_reset _ _)
  exact (Nat.cast_le.mpr h).trans
    (reset_price (by omega : 1 ≤ 2*P) ho (consolidate_fits hf ho hp))

end
end SFM.Repair
