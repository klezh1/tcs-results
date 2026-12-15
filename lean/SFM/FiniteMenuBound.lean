module

public import SFM.FiniteMenu

/-!
# An a priori affine list from a coefficient bound or a straight-line depth

For fixed address space there are only finitely many affine forms of bounded
rational height. An alternative construction starts with given finite lists
of forms and multipliers, and takes a finite number of rounds of binary
linear combinations. The branches need not be listed in advance: any
selection rule using just these operations stays within the same menu.
-/

@[expose] public section
namespace SFM.FiniteMenu

open Finset Kernels
open scoped Classical
noncomputable section

variable {Q : Type} {B D : ℕ}

/-- A rational number needs one signed numerator and one positive denominator. -/
def height (q : ℚ) := max q.num.natAbs q.den

def rationals (B : ℕ) : Finset ℚ :=
  univ.image fun z : Fin (2 * B + 1) × Fin (B + 1) =>
    (((z.1.val : ℤ) - B : ℤ) : ℚ) / (z.2.val : ℚ)

theorem mem_rationals {q : ℚ} (hq : height q ≤ B) : q ∈ rationals B := by
  obtain ⟨hn, hd⟩ := max_le_iff.mp hq
  let z : Fin (2 * B + 1) := ⟨(q.num + B).toNat, by omega⟩
  let w : Fin (B + 1) := ⟨q.den, by omega⟩
  have hz : (z.val : ℤ) - B = q.num := by dsimp [z]; omega
  refine mem_image.mpr ⟨(z,w), mem_univ _, ?_⟩
  change (((z.val : ℤ) - B : ℤ) : ℚ) / (q.den : ℚ) = q
  rw [hz, Rat.num_div_den]

section
variable [Fintype Q]

/-- The height counts the constant coefficient too. -/
def size (a : Form Q) : ℕ :=
  max (height a.constant) (univ.sup fun q => height (a.coeff q))

/-- Enumerate every coordinate from the same finite rational list. -/
def catalogue (Q : Type) [Fintype Q] (B : ℕ) : Finset (Form Q) :=
  listForms (fun v : ↥(rationals B) × (Q → ↥(rationals B)) =>
    ⟨v.1.val, fun q => (v.2 q).val⟩)

theorem mem_catalogue {a : Form Q} (h : size a ≤ B) : a ∈ catalogue Q B := by
  obtain ⟨hc, hu⟩ := max_le_iff.mp h
  let c : ↥(rationals B) := ⟨a.constant, mem_rationals hc⟩
  let v : Q → ↥(rationals B) := fun q =>
    ⟨a.coeff q, mem_rationals ((le_sup (f := fun t => height (a.coeff t))
      (mem_univ q)).trans hu)⟩
  exact mem_image.mpr ⟨(c, v), mem_univ _, rfl⟩

theorem subset_catalogue (F : Finset (Form Q)) : F ⊆ catalogue Q (F.sup size) :=
  fun _ ha => mem_catalogue (le_sup ha)

/-- The maximum over even an unexecuted branch is taken *before* the prior. -/
def uniform {I J : Type} [Fintype I] [Fintype J] (M : Menu Q I J) :
    Simulation M (menu (catalogue Q ((forms M).sup size))) :=
  cover M (subset_catalogue _)

end

variable {F : Finset (Form Q)} {C : Finset ℚ}

/-- One parallel layer of every possible admissible linear combination. -/
def step (F : Finset (Form Q)) (C : Finset ℚ) : Finset (Form Q) :=
  F ∪ listForms (fun t : ↥F × ↥F × ↥C × ↥C =>
    t.1.val.combine t.2.1.val t.2.2.1.val t.2.2.2.val)

/-- Repeated closure bounded by the depth of a measured expression. -/
def expand (F : Finset (Form Q)) (C : Finset ℚ) : ℕ → Finset (Form Q)
  | 0 => F
  | d + 1 => step (expand F C d) C

theorem step_subset (F : Finset (Form Q)) (C : Finset ℚ) : F ⊆ step F C :=
  fun _ h => mem_union_left _ h

theorem expand_mono (F : Finset (Form Q)) (C : Finset ℚ) :
    Monotone (expand F C) :=
  monotone_nat_of_le_succ fun _ => step_subset _ _

theorem subset_expand (F : Finset (Form Q)) (C : Finset ℚ) (d : ℕ) : F ⊆ expand F C d :=
  expand_mono F C (Nat.zero_le d)

theorem mem_step {a b : Form Q} {u v : ℚ} (ha : a ∈ F) (hb : b ∈ F)
    (hu : u ∈ C) (hv : v ∈ C) : a.combine b u v ∈ step F C := by
  exact mem_union_right _ (mem_image.mpr
    ⟨(⟨a,ha⟩, ⟨b,hb⟩, ⟨u,hu⟩, ⟨v,hv⟩), mem_univ _, rfl⟩)

theorem mem_expand {a b : Form Q} {u v : ℚ}
    (ha : a ∈ expand F C B) (hb : b ∈ expand F C D) (hu : u ∈ C) (hv : v ∈ C) :
    a.combine b u v ∈ expand F C (max B D + 1) :=
  mem_step (expand_mono F C (le_max_left B D) ha)
    (expand_mono F C (le_max_right B D) hb) hu hv

/-- All raw entries and constants from the coefficient alphabet. -/
def atoms (Q : Type) [Fintype Q] (C : Finset ℚ) : Finset (Form Q) :=
  listForms entry ∪ listForms (fun c : ↥C => const c.val)

theorem entry_mem [Fintype Q] (q : Q) (C : Finset ℚ) : entry q ∈ atoms Q C :=
  mem_union_left _ (mem_listForms _ q)

theorem const_mem [Fintype Q] {c : ℚ} (hc : c ∈ C) : const c ∈ atoms Q C :=
  mem_union_right _ (mem_listForms (fun t : ↥C => const t.val) ⟨c,hc⟩)

/-- A branch of a measured computation. Discrete decisions, e.g. which
argument of a maximum won, simply select a branch and do not add new
coefficients. -/
inductive Generated (F : Finset (Form Q)) (C : Finset ℚ) : ℕ → Form Q → Prop
  | atom {a : Form Q} (h : a ∈ F) : Generated F C 0 a
  | combine {a b : Form Q} {u v : ℚ} {d e : ℕ}
      (ha : Generated F C d a) (hb : Generated F C e b) (hu : u ∈ C) (hv : v ∈ C) :
      Generated F C (max d e + 1) (a.combine b u v)
  | weaken {a : Form Q} {d e : ℕ} (ha : Generated F C d a) (h : d ≤ e) :
      Generated F C e a

theorem Generated.mem {a : Form Q} (h : Generated F C D a) : a ∈ expand F C D := by
  induction h with
  | atom ha => exact ha
  | combine _ _ hu hv ih₁ ih₂ => exact mem_expand ih₁ ih₂ hu hv
  | weaken _ h ih => exact expand_mono F C h ih

/-- A uniform height also suffices for all of the generated branches. -/
theorem Generated.bounded [Fintype Q] {a : Form Q} (h : Generated F C D a) :
    a ∈ catalogue Q ((expand F C D).sup size) :=
  subset_catalogue _ h.mem

/-- Measuring an ordered list of weighted terms only uses binary sums. -/
def linear (l : List (ℚ × Form Q)) : Form Q :=
  l.foldr (fun t a => t.2.combine a t.1 1) (const 0)

theorem eval_linear [Fintype Q] (l : List (ℚ × Form Q)) (x : Q → ℝ) :
    (linear l).eval x = (l.map fun t => (t.1 : ℝ) * t.2.eval x).sum := by
  induction l with
  | nil => simp [linear]
  | cons t l ih =>
    change (t.2.combine (linear l) t.1 1).eval x = _
    simp [Form.eval_combine, ih]

theorem linear_supported {h : List Q} {l : List (ℚ × Form Q)}
    (hs : ∀ t ∈ l, t.2.Supported h) : (linear l).Supported h := by
  induction l with
  | nil => exact const_supported _
  | cons t l ih =>
    exact Form.combine_supported (hs t List.mem_cons_self)
      (ih fun s hs' => hs s (List.mem_cons_of_mem _ hs')) _ _

theorem linear_mem {l : List (ℚ × Form Q)}
    (hz : const 0 ∈ F) (ho : 1 ∈ C) (hs : ∀ t ∈ l, t.1 ∈ C ∧ t.2 ∈ F) :
    linear l ∈ expand F C l.length := by
  induction l with
  | nil => exact hz
  | cons t l ih =>
    obtain ⟨hu,ha⟩ := hs t List.mem_cons_self
    exact mem_step (subset_expand F C l.length ha)
      (ih fun s hs' => hs s (List.mem_cons_of_mem _ hs')) hu ho

end
end SFM.FiniteMenu
