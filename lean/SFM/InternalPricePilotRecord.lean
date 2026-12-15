module

public import SFM.InternalPricePilotBook
public import SFM.FiniteMenuInstruction

/-!
# The paid affine record of a whole comparison ledger

The two directions of one pilot read the same four corners, using the
original order. A charge entry multiplies that common rectangle by the
stage radius. Summing over the occurrence indices pays both directions
including repeated instructions.
-/

@[expose] public section
namespace SFM.InternalPrice.PilotRoute.Book
open Finset Kernels FiniteMenu FiniteMenu.Catalogue PriceTransport BaseField
open scoped Classical
noncomputable section

variable {α ι : Type} [DecidableEq α] {n : ℕ}
  (B : Book α ι) (A : ι → Finset α) (proj : Finset α → Addr n)
  {paid : List (Addr n)} {G : Global n}

def mask (j : B.Address) :=
  (B.instr j.1).maskForm A proj (B.time (B.instr j.1)) j.2.1

def price (j : B.Address) :=
  let a := B.mask A proj j
  a.combine a ((B.instr j.1).weight (B.time (B.instr j.1)) j.2.1) 0

def costForm := totalForm (B.price A proj) univ

theorem mask_eval (j : B.Address) (w : Addr n → ℝ) (off : ℝ) :
    (B.mask A proj j).eval w =
      (B.atCut j).volume A (fun U => w (proj U) - off) := by
  rw [mask,Instruction.mask_eval _ _ _ _ _ _ off]
  exact (cut_volume A (B.instr j.1).pre (B.pilot j.1) _
    (B.instr j.1).perm j.2).symm

theorem mask_paid (hp : ∀ I ∈ B.acts, I.physical A proj (B.time I) ⊆ paid)
    (j : B.Address) : (B.mask A proj j).Supported paid :=
  (B.instr j.1).mask_paid A proj _ (hp _ (B.acts.get_mem j.1)) _ j.2.1.isLt

theorem mask_mem (hs : G.Sized) (j : B.Address) : B.mask A proj j ∈ G.measured :=
  G.four ((by decide : 2 ≤ 16).trans hs.R)

theorem price_eval (j : B.Address) (w : Addr n → ℝ) (off : ℝ) :
    (B.price A proj j).eval w =
      (B.pilot j.1).radius j.2.1 * (B.atCut j).volume A (fun U => w (proj U) - off) := by
  rw [price, Form.eval_combine, B.mask_eval A proj j w off, Rat.cast_zero, zero_mul, add_zero]
  exact congrArg (· * (B.atCut j).volume A (fun U => w (proj U) - off))
    ((B.instr j.1).weight_eq (B.time (B.instr j.1)) j.2.1)

theorem price_paid (hp : ∀ I ∈ B.acts, I.physical A proj (B.time I) ⊆ paid)
    (j : B.Address) : (B.price A proj j).Supported paid :=
  Form.combine_supported (B.mask_paid A proj hp j) (B.mask_paid A proj hp j) _ _

theorem price_mem (hs : G.Sized) (hc : ∀ I ∈ B.acts, I.Capped n) (j : B.Address) :
    B.price A proj j ∈ step G.measured G.numbers :=
  mem_step (B.mask_mem A proj hs j) (B.mask_mem A proj hs j)
    ((B.instr j.1).weight_mem _ hs (hc _ (B.acts.get_mem j.1)) j.2.1) G.zero

theorem cost_eval (w : Addr n → ℝ) (off : ℝ) :
    (B.costForm A proj).eval w =
      measuredBill A (fun U => w (proj U) - off) B.time B.acts := by
  let f := fun U => w (proj U) - off
  rw [costForm, eval_total, Fintype.sum_sigma, measuredBill, ← B.sum_acts]
  apply sum_congr rfl
  intro i _
  have he := (B.pilot i).total A (B.instr i).pre (B.instr i).old (B.instr i).newOrder
    id (B.instr i).perm f
  refine Eq.trans ?_ he
  rw [Mixture.total]
  refine sum_congr rfl fun j _ => ?_
  rw [B.price_eval A proj _ w off,Pilot.unit,one_mul]
  rfl

theorem cost_paid (hp : ∀ I ∈ B.acts, I.physical A proj (B.time I) ⊆ paid) :
    (B.costForm A proj).Supported paid :=
  total_supported (B.price_paid A proj hp) _

theorem cost_mem (hs : G.Sized) (hc : ∀ I ∈ B.acts, I.Capped n)
    (hsz : Fintype.card B.Address ≤ G.bound) : B.costForm A proj ∈ G.sums :=
  total_le (B.price_mem A proj hs hc) _ (by rw [card_univ]; exact hsz)

end
end SFM.InternalPrice.PilotRoute.Book
