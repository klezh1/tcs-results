module

public import SFM.MeasuredSamplePayoff
public import SFM.SampleGrid

/-!
# Four-corner measurements and a supported binary choice

A single finite sign menu, chosen for the ground set, contains every
rectangle mass. The four queried subsets of the first child together
with the four old parent corners also supply the second child's corners.
Thus no query is needed to obtain the other denominator after a split.
The bias uses two measured affine forms, even when the same address
appears at several corners.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset Kernels Interleave FiniteMenu.Simulation
open scoped Classical
noncomputable section

variable {α Y : Type} [DecidableEq α] {P U V W : Finset α} {h : List (Finset α)}
    {d H : ℕ}

/-- The mass expression, with coefficients on the original ground set. -/
def rectangle (P U V : Finset α) : Form (Finset α) :=
  ((FiniteMenu.entry (P ∪ U)).combine (FiniteMenu.entry (P ∪ V)) 1 1).combine
    ((FiniteMenu.entry P).combine (FiniteMenu.entry (P ∪ U ∪ V)) 1 1) 1 (-1)

/-- All four observations are present, including coincident corners. -/
structure Paid (h : List (Finset α)) (P U V : Finset α) : Prop where
  base : P ∈ h
  row : P ∪ U ∈ h
  column : P ∪ V ∈ h
  top : P ∪ U ∪ V ∈ h

theorem Paid.supported (p : Paid h P U V) : (rectangle P U V).Supported h :=
  Form.combine_supported
    (Form.combine_supported (FiniteMenu.entry_supported p.row)
      (FiniteMenu.entry_supported p.column) _ _)
    (Form.combine_supported (FiniteMenu.entry_supported p.base)
      (FiniteMenu.entry_supported p.top) _ _) _ _

theorem Paid.mono {l : List (Finset α)} (p : Paid h P U V)
    (hl : ∀ q ∈ h, q ∈ l) : Paid l P U V :=
  ⟨hl _ p.base, hl _ p.row, hl _ p.column, hl _ p.top⟩

theorem Paid.transpose (p : Paid h P U V) : Paid h P V U :=
  ⟨p.base, p.column, p.row, by rw [union_right_comm]; exact p.top⟩

theorem Paid.rows (p : Paid h P (U ∪ W) V) (a : Paid h P U V) :
    Paid h (P ∪ U) W V :=
  ⟨a.row, by rw [union_assoc]; exact p.row, a.top, by rw [union_assoc P U W]; exact p.top⟩

theorem Paid.columns (p : Paid h P U (V ∪ W)) (a : Paid h P U V) :
    Paid h (P ∪ V) U W :=
  (p.transpose.rows a.transpose).transpose

/-- The newest query is always at the head of the address list. -/
def post (h : List (Finset α)) (P U V : Finset α) : List (Finset α) :=
  (P ∪ U ∪ V) :: P :: (P ∪ V) :: (P ∪ U) :: h

theorem post_paid (h : List (Finset α)) (P U V : Finset α) : Paid (post h P U V) P U V := by
  constructor <;> simp [post]

theorem Paid.post (p : Paid h P U V) (Q X Y : Finset α) :
    Paid (post h Q X Y) P U V :=
  p.mono (by intro a ha; simp [MeasuredSample.post, ha])

variable {F : Finset (Form (Finset α))}

/-- Four actual queries. The last reply exposes every newly paid sign. -/
def read (F : Finset (Form (Finset α))) (h : List (Finset α)) (P U V : Finset α)
    (k : Menu.Signs ↥F → Tree (FiniteMenu.menu F) Y (post h P U V) d H) :
    Tree (FiniteMenu.menu F) Y h (d + 4) H :=
  .query (P ∪ U) fun _ => .query (P ∪ V) fun _ => .query P fun _ => .query (P ∪ U ∪ V) k

variable [Fintype α]

theorem eval_rectangle (P U V : Finset α) (f : Finset α → ℝ) :
    (rectangle P U V).eval f = mass f P U V := by
  simp [rectangle, Form.eval_combine, mass]
  ring

/-- A fixed finite list contains all numerators and denominators. -/
def rectForms (α : Type) [DecidableEq α] [Fintype α] : Finset (Form (Finset α)) :=
  FiniteMenu.listForms (fun t : Finset α × Finset α × Finset α => rectangle t.1 t.2.1 t.2.2)

theorem rect_mem (hF : rectForms α ⊆ F) (P U V : Finset α) : rectangle P U V ∈ F :=
  hF (FiniteMenu.mem_listForms (fun t : Finset α × Finset α × Finset α =>
    rectangle t.1 t.2.1 t.2.2) (P, U, V))

theorem payoff_read (F : Finset (Form (Finset α))) (f : Finset α → ℝ) (g : Y → ℝ)
    (h : List (Finset α)) (P U V : Finset α)
    (k : Menu.Signs ↥F → Tree (FiniteMenu.menu F) Y (post h P U V) d H) :
    payoff (FiniteMenu.menu F) f g (read F h P U V k) =
      payoff (FiniteMenu.menu F) f g (k (FiniteMenu.observe F f (post h P U V))) := by
  rfl

/-- Read a first child and send the resulting ratio bit to the continuation. -/
def split (hF : rectForms α ⊆ F) (p : Paid h P U V) (X Y' : Finset α)
    (left right : Tree (FiniteMenu.menu F) Y (post h P X Y') d H) :
    Tree (FiniteMenu.menu F) Y h (d + 4) (H + 1) :=
  read F h P X Y' fun _ => .signal
    (FiniteMenu.coin (rect_mem hF P X Y') (rect_mem hF P U V)
      (post_paid h P X Y').supported (p.post P X Y').supported)
    (fun b => if b then left else right)

/-- The weighted identity avoids division at zero, where the ratio guard
returns false. No lower bound on the size of a positive mass is needed. -/
theorem payoff_split (hF : rectForms α ⊆ F) (p : Paid h P U V)
    (f : Finset α → ℝ) (g : Y → ℝ) (X Y' : Finset α)
    (left right : Tree (FiniteMenu.menu F) Y (post h P X Y') d H) {y : ℝ}
    (hx : 0 ≤ mass f P X Y') (hy : 0 ≤ y) (hm : mass f P U V = mass f P X Y' + y) :
    mass f P U V * payoff (FiniteMenu.menu F) f g (split hF p X Y' left right) =
      mass f P X Y' * payoff (FiniteMenu.menu F) f g left +
        y * payoff (FiniteMenu.menu F) f g right := by
  let r : Ratio (Finset α) := ⟨rectangle P X Y', rectangle P U V⟩
  have hr : mass f P U V * r.prob f = mass f P X Y' := by
    rcases (show 0 ≤ mass f P U V by rw [hm]; exact add_nonneg hx hy).eq_or_lt with he | he
    · rw [← he, zero_mul]
      linarith
    · have hle : mass f P X Y' ≤ mass f P U V := by linarith
      simp only [Ratio.prob, r, eval_rectangle, hx, he, hle, and_self, ite_true]
      exact mul_div_cancel₀ _ he.ne'
  have hr' : mass f P U V * (1 - r.prob f) = y := by
    rw [mul_sub, mul_one, hr]
    linarith
  rw [split, payoff_read, payoff]
  change mass f P U V * (r.prob f * payoff (FiniteMenu.menu F) f g left +
    (1 - r.prob f) * payoff (FiniteMenu.menu F) f g right) = _
  rw [mul_add, ← mul_assoc, hr, ← mul_assoc, hr']

end
end SFM.MeasuredSample
