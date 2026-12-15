module

public import SFM.InternalPricePilotRecord
public import SFM.InternalPricePilotLottery

/-!
# Reading the common scalar and selection masses

Expanding a single entry uses five layers of rational sums, regardless
of the number of phases or the order of their accumulation. A single
finite total then exposes the common scalar from the launch history.
-/

@[expose] public section
namespace SFM.InternalPrice.PilotRoute
open Finset Kernels FiniteMenu FiniteMenu.Catalogue BaseField
open scoped Classical
noncomputable section

variable {α ι W : Type} [DecidableEq α] {n : ℕ} {G : Global n}
  {paid : List (Addr n)}

def scaleForm (u : ℚ) (a : Form (Addr n)) := a.combine a u 0

theorem scale_eval (u : ℚ) (a : Form (Addr n)) (w : Addr n → ℝ) :
    (scaleForm u a).eval w = u * a.eval w := by simp [scaleForm,Form.eval_combine]

theorem scale_paid {a : Form (Addr n)} (ha : a.Supported paid) (u : ℚ) :
    (scaleForm u a).Supported paid := Form.combine_supported ha ha _ _

theorem scale_mem {F : Forms n} {C : Finset ℚ} {a : Form (Addr n)} {u : ℚ}
    (ha : a ∈ F) (hu : u ∈ C) (hz : 0 ∈ C) : scaleForm u a ∈ step F C :=
  mem_step ha ha hu hz

namespace Book
variable (B : Book α ι) (A : ι → Finset α) (proj : Finset α → Addr n)

theorem price_depth (hs : G.Sized) (hc : ∀ I ∈ B.acts, I.Capped n) (j : B.Address) :
    B.price A proj j ∈ expand G.seed G.numbers 3 := by
  have hm : B.mask A proj j ∈ expand G.seed G.numbers 2 :=
    minus_mem (mem_step (G.seed_entry _) (G.seed_entry _) G.one G.one)
      (mem_step (G.seed_entry _) (G.seed_entry _) G.one G.one) G.one G.neg
  exact mem_step hm hm ((B.instr j.1).weight_mem _ hs (hc _ (B.acts.get_mem j.1)) j.2.1) G.zero

end Book

namespace Setup

variable [Fintype W] (S : Setup α ι W) (A : ι → Finset α) (proj : Finset α → Addr n)

structure Record (G : Global n) (paid : List (Addr n)) where
  sized : G.Sized
  length : Fintype.card S.Address ≤ G.bound
  capped : ∀ w, ∀ I ∈ (S.window w).acts, I.Capped n
  read : ∀ w, ∀ I ∈ (S.window w).acts,
    I.physical A proj ((S.window w).time I) ⊆ paid
  act : W → ℚ
  listed : ∀ w, act w ∈ G.numbers
  prob : ∀ w, (act w : ℝ) = S.p w
  inv : ℚ
  number : inv ∈ G.numbers
  factor : (inv : ℝ) = S.d⁻¹

namespace Record

variable {A S proj} (R : S.Record A proj G paid)

def mass (j : S.Address) :=
  scaleForm (R.act j.1) ((S.window j.1).mask A proj j.2)

def part (j : S.Address) :=
  scaleForm R.inv (scaleForm (R.act j.1) ((S.window j.1).price A proj j.2))

def bound := totalForm R.part univ

theorem mass_paid (j : S.Address) : (R.mass j).Supported paid :=
  scale_paid ((S.window j.1).mask_paid A proj (R.read j.1) j.2) _

theorem mass_menu : masses R.mass ⊆ G.target :=
  G.mass_menu (fun j => scale_mem
    ((S.window j.1).mask_mem A proj R.sized j.2) (R.listed j.1) G.zero) R.length

theorem mass_eval (j : S.Address) (x : Addr n → ℝ) (off : ℝ) :
    (R.mass j).eval x = S.weight A (fun U => x (proj U) - off) j := by
  rw [mass,scale_eval,R.prob,Book.mask_eval _ _ _ _ _ off]
  rfl

theorem bound_paid : R.bound.Supported paid :=
  total_supported (f := R.part) (fun j => scale_paid (scale_paid
    ((S.window j.1).price_paid A proj (R.read j.1) j.2) _) _) _

theorem bound_mem : R.bound ∈ G.sums := by
  refine total_le (f := R.part) ?_ univ (by rw [card_univ]; exact R.length)
  intro j
  have h₁ := (S.window j.1).price_depth A proj R.sized (R.capped j.1) j.2
  have h₂ := scale_mem h₁ (R.listed j.1) G.zero
  have h₃ : 4 ≤ G.bound := (by decide : 4 ≤ 16).trans R.sized.R
  exact scale_mem (expand_mono G.seed G.numbers h₃ h₂) R.number G.zero

theorem bound_eval (x : Addr n → ℝ) (off : ℝ) :
    R.bound.eval x = S.scalar A (fun U => x (proj U) - off) := by
  rw [bound,eval_total,Fintype.sum_sigma,scalar,total,div_eq_mul_inv,mul_comm,
    mul_sum]
  apply sum_congr rfl
  intro w _
  have he := (S.window w).cost_eval A proj x off
  rw [Book.costForm, eval_total] at he
  rw [Book.bill, ← he, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [part,scale_eval,scale_eval,R.factor,R.prob]

end Record
end Setup
end
end SFM.InternalPrice.PilotRoute
