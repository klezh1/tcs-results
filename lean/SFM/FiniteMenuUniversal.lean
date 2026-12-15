module

public import SFM.FiniteMenuCoefficients

/-!
# A common menu across all minor dimensions

Fix the physical address space, the largest local dimension and a finite
alphabet of offsets. The same finite list handles every sign plan on
every such local space, under arbitrary address maps and paid offsets.
The alphabet can itself be a finite stock of earlier affine expressions.
-/

@[expose] public section
namespace SFM.FiniteMenu

open Finset Kernels Transfer
open scoped Classical
noncomputable section

variable {Q P : Type} {D F : Finset (Form Q)} {n : ℕ}

/-- One contribution to a local sign or price. -/
def term (φ : P → Q) (ψ : P → Form Q) (a : Form P) (p : P) :=
  (entry (φ p)).combine (ψ p) (a.coeff p) (-(a.coeff p))

theorem total_term [Fintype P] (φ : P → Q) (ψ : P → Form Q)
    {a : Form P} (hz : a.constant = 0) :
    totalForm (term φ ψ a) univ = corrected φ ψ a := by
  apply form_ext
  · simp [totalForm, term, entry, corrected, push, correction, Form.combine, hz]
  · intro q
    simp only [totalForm, term, entry, corrected, push, correction, Form.combine,
      neg_mul, one_mul, sum_add_distrib, sum_neg_distrib, mul_ite, mul_one, mul_zero, eq_comm]

theorem corrected_offset [Fintype P] (φ : P → Q) (o : Option Q) (a : Form P) :
    corrected φ (fun _ => offset o) a = project φ o a := by
  apply form_ext <;>
    simp only [corrected, correction, project, Form.combine, sum_mul, neg_mul, one_mul, implies_true]

namespace Local

/-- Physical entries and one affine offset per address. -/
def shifts [Fintype Q] (D : Finset (Form Q)) : Finset (Form Q) :=
  insert (const 0) (listForms entry ∪ D)

def weights (n : ℕ) : Finset ℚ := alphabet n ∪ (alphabet n).image Neg.neg

/-- Local sign forms and prices, for all choices of dimension and correction. -/
def universal [Fintype Q] (D : Finset (Form Q)) (n : ℕ) : Finset (Form Q) :=
  differences Q ∪ totals (step (shifts D) (weights n)) (2 ^ n)

variable [Fintype Q] {β : Type} [Fintype β] [DecidableEq β]

theorem entry_mem_shifts (q : Q) (D : Finset (Form Q)) : entry q ∈ shifts D :=
  mem_insert_of_mem (mem_union_left _ (mem_listForms entry q))

theorem offset_mem_shifts (o : Option Q) (D : Finset (Form Q)) :
    offset o ∈ shifts D := by
  cases o with
  | none => exact mem_insert_self ..
  | some q => exact entry_mem_shifts q D

theorem shifts_of_mem {b : Form Q} (hb : b ∈ D) : b ∈ shifts D :=
  mem_insert_of_mem (mem_union_right _ hb)

omit [DecidableEq β] in
theorem universal_mem (hn : Fintype.card β ≤ n) (φ : Finset β → Q)
    (ψ : Finset β → Form Q) (hs : ∀ p, ψ p ∈ shifts D) {a : Form (Finset β)}
    (hz : a.constant = 0) (hw : ∀ p, a.coeff p ∈ alphabet n) :
    corrected φ ψ a ∈ universal D n := by
  rw [← total_term φ ψ hz]
  apply mem_union_right
  apply total_le _ _ (by rw [card_univ]; exact table_size hn)
  intro p
  exact mem_step (entry_mem_shifts _ D) (hs p) (mem_union_left _ (hw p))
    (mem_union_right _ (mem_image_of_mem _ (hw p)))

theorem sign_mem (hn : Fintype.card β ≤ n) (φ : Finset β → Q)
    (ψ : Finset β → Form Q) (hs : ∀ p, ψ p ∈ shifts D)
    (i : SignMenu.Index β) : corrected φ ψ ((SignMenu.menu β).form i) ∈ universal D n :=
  universal_mem hn φ ψ hs rfl (menu_alphabet hn i)

theorem universal_family {α : Type} [Fintype α] [DecidableEq α]
    (hn : Fintype.card β ≤ n) (D : Finset (Form (Finset α))) :
    family α β ⊆ universal D n := by
  intro a ha
  rcases mem_union.mp ha with ha | ha
  · exact mem_union_left _ ha
  obtain ⟨⟨φ,o,b⟩,_,rfl⟩ := mem_image.mp ha
  obtain ⟨hz,hw⟩ := small_bound hn b.property
  rw [← corrected_offset]
  exact universal_mem hn φ _ (fun _ => offset_mem_shifts o D) hz hw

/-- A single list works even when the subproblem size, labelling and
symbolic correction are chosen using the history and prior. -/
theorem universal_minimum (hn : Fintype.card β ≤ n) (hf : universal D n ⊆ F)
    (φ : Finset β → Q) (ψ : Finset β → Form Q) (hs : ∀ p, ψ p ∈ shifts D) :
    ∃ p : Plan Q (Menu.Signs ↥F) (Finset β)
        ((Fintype.card β + 1) * (Fintype.card β ^ 2 + 1)),
        ∀ (x : Q → ℝ) (h : List Q), (∀ a, (ψ a).Supported h) →
          IsSubmodular (fun a => x (φ a) - (ψ a).eval x) →
          IsMinimizer (fun a => x (φ a) - (ψ a).eval x)
            (SignOracle.finish (observe F) x h p).2 := by
  let : Fintype (SignMenu.Index β) := Fintype.ofFinite _
  have hF : comparisons (SignMenu.menu β) φ ψ ⊆ F := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hf (sign_mem hn φ ψ hs i)
  obtain ⟨p, hp⟩ := SignMenu.cubic_plan β
  obtain ⟨t, ht⟩ := corrected_plan (SignMenu.menu β) φ ψ hF [] p
  refine ⟨t, fun x h hs hx => ?_⟩
  rw [(ht x h (by simp) hs).1, SignOracle.finish_run]
  exact hp _ hx

end Local

/-- One observation list fixed by public size bounds and initial finite
alphabets, before selecting an input distribution or an adaptive branch. -/
def complete [Fintype Q] (D : Finset (Form Q)) (C : Finset ℚ) (d N n : ℕ) :=
  stock (Local.universal D n) C d N n

theorem complete_family {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (hn : Fintype.card β ≤ n) (D : Finset (Form (Finset α)))
    (C : Finset ℚ) (d N : ℕ) : Local.family α β ⊆ complete D C d N n :=
  (Local.universal_family hn D).trans ((subset_expand _ C d).trans (stock_measured _ _ _ _ _))

end
end SFM.FiniteMenu
