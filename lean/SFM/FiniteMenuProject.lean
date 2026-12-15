module

public import SFM.FiniteMenuBound
public import SFM.SignMenu

/-!
# Running a small-table plan inside a larger menu

A local address is mapped to a physical address. The local table may also
subtract a fixed paid offset. A collision of addresses is harmless and
simply adds the coefficients of the local comparison. The physical plan
uses one query per local query. Its continuation can retain both the
physical history and the local addresses needed to price a witness.
-/

@[expose] public section
namespace SFM.FiniteMenu

open Finset Kernels Transfer
open scoped Classical
noncomputable section

variable {P Q I J Y : Type} {h : List Q} {k : List P} {d H : ℕ} {F : Finset (Form Q)}

def offset : Option Q → Form Q
  | none => const 0
  | some q => entry q

theorem offset_paid {q : Q} (hq : q ∈ h) : (offset (some q)).Supported h :=
  entry_supported hq

theorem offset_free : (offset (Q := Q) none).Supported h :=
  const_supported _

variable [Fintype P]

def push (φ : P → Q) (a : Form P) : Form Q :=
  ⟨a.constant, fun q => ∑ p, if φ p = q then a.coeff p else 0⟩

def project (φ : P → Q) (o : Option Q) (a : Form P) : Form Q :=
  (push φ a).combine (offset o) 1 (-(∑ p, a.coeff p))

theorem push_supported {φ : P → Q} {a : Form P} (ha : a.Supported k)
    (hk : ∀ p ∈ k, φ p ∈ h) : (push φ a).Supported h := by
  intro q hq
  refine sum_eq_zero fun p _ => ?_
  by_cases he : φ p = q
  · have hp : p ∉ k := fun hp => hq (he ▸ hk p hp)
    simp [ha p hp]
  · simp [he]

theorem project_supported {φ : P → Q} {o : Option Q} {a : Form P}
    (ha : a.Supported k) (hk : ∀ p ∈ k, φ p ∈ h) (ho : (offset o).Supported h) :
    (project φ o a).Supported h :=
  Form.combine_supported (push_supported ha hk) ho _ _

section
variable [Fintype Q]

def localTable (φ : P → Q) (o : Option Q) (x : Q → ℝ) : P → ℝ :=
  fun p => x (φ p) - (offset o).eval x

omit [Fintype P] in
@[simp] theorem local_none (φ : P → Q) (x : Q → ℝ) :
    localTable φ none x = x ∘ φ := by
  funext p
  simp [localTable, offset]

omit [Fintype P] in
@[simp] theorem local_some (φ : P → Q) (q : Q) (x : Q → ℝ) (p : P) :
    localTable φ (some q) x p = x (φ p) - x q := by
  simp [localTable, offset]

theorem eval_push (φ : P → Q) (a : Form P) (x : Q → ℝ) :
    (push φ a).eval x = a.eval (x ∘ φ) := by
  simp only [Form.eval, push, Rat.cast_sum, apply_ite Rat.cast, Rat.cast_zero, sum_mul,
    ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem eval_project (φ : P → Q) (o : Option Q) (a : Form P) (x : Q → ℝ) :
    (project φ o a).eval x = a.eval (localTable φ o x) := by
  rw [project, Form.eval_combine, eval_push]
  simp only [Form.eval, Rat.cast_one, Rat.cast_neg, Rat.cast_sum, one_mul,
    localTable, Function.comp_apply, mul_sub, sum_sub_distrib, ← sum_mul]
  ring

/-- Every setting, including every replacement of a contracted address
or of its offset, is available in one list. -/
def projections (Q : Type) [Fintype Q] (A : Finset (Form P)) : Finset (Form Q) :=
  listForms fun z : (P → Q) × Option Q × ↥A => project z.1 z.2.1 z.2.2.val

theorem project_mem {a : Form P} {A : Finset (Form P)} (ha : a ∈ A)
    (φ : P → Q) (o : Option Q) : project φ o a ∈ projections Q A :=
  mem_image.mpr ⟨(φ, o, ⟨a,ha⟩), mem_univ _, rfl⟩

end

/-- Data needed to run an indexed local menu in the physical menu. -/
structure Projected (M : Menu P I J) (φ : P → Q) (o : Option Q)
    (F : Finset (Form Q)) : Prop where
  signs : ∀ i, project φ o (M.form i) ∈ F
  num : ∀ j, project φ o (M.ratio j).num ∈ F
  den : ∀ j, project φ o (M.ratio j).den ∈ F

namespace Projected

variable {M : Menu P I J} {φ : P → Q} {o : Option Q} (e : Projected M φ o F)

theorem of_subset [Fintype I] [Fintype J] [Fintype Q] (M : Menu P I J) (φ : P → Q)
    (o : Option Q) (hf : projections Q (forms M) ⊆ F) : Projected M φ o F where
  signs i := hf (project_mem (mem_union_left _ (mem_union_left _ (mem_listForms _ i))) _ _)
  num j := hf (project_mem (mem_union_left _ (mem_union_right _ (mem_listForms _ j))) _ _)
  den j := hf (project_mem (mem_union_right _ (mem_listForms _ j)) _ _)

/-- Read only the tests supported on the virtual history, even when more
physical addresses happen to have been queried. -/
def decode (k : List P) (v : Menu.Signs ↥F) : Menu.Signs I :=
  fun i => if (M.form i).Supported k then v ⟨_, e.signs i⟩ else (false,false)

def label (hk : ∀ p ∈ k, φ p ∈ h) (ho : (offset o).Supported h)
    (s : M.Label k) : (menu F).Label h :=
  coin (e.num s.val) (e.den s.val) (project_supported s.property.1 hk ho)
    (project_supported s.property.2 hk ho)

def plan (k : List P) : {d : ℕ} → Plan P (Menu.Signs I) Y d → Plan Q (Menu.Signs ↥F) Y d
  | _, .output y => .output y
  | _, .query p next => .query (φ p) fun v => plan (p :: k) (next (e.decode (p :: k) v))

omit [Fintype P] in
theorem extend {p : P} (hk : ∀ t ∈ k, φ t ∈ h) :
    ∀ t ∈ p :: k, φ t ∈ φ p :: h := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (hk _ ht)

omit [Fintype P] in
theorem keep {p : P} (ho : (offset o).Supported h) :
    (offset o).Supported (φ p :: h) :=
  support_mono ho (fun _ ht => List.mem_cons_of_mem _ ht)

def policy :
    {k : List P} → {h : List Q} → {d H : ℕ} →
    (∀ p ∈ k, φ p ∈ h) → (offset o).Supported h →
    Policy P (Menu.Signs I) Y M.Label k d H →
      Policy Q (Menu.Signs ↥F) Y (menu F).Label h d H
  | _, _, _, _, _, _, .output y => .output y
  | k, _, _, _, hk, ho, .query p next => .query (φ p) fun v =>
      policy (extend hk) (keep ho) (next (e.decode (p :: k) v))
  | _, _, _, _, hk, ho, .signal s next => .signal (e.label hk ho s) fun b =>
      policy hk ho (next b)

variable [Fintype Q]

theorem decode_eq (hk : ∀ p ∈ k, φ p ∈ h) (ho : (offset o).Supported h) (x : Q → ℝ) :
    e.decode k (observe F x h) = M.restrictSigns k (M.signs (localTable φ o x)) := by
  funext i
  by_cases hs : (M.form i).Supported k
  · rw [decode, ite_eq_left hs,
      observe_form (e.signs i) (project_supported hs hk ho), eval_project]
    simp only [Menu.restrictSigns, Menu.signs, ite_eq_left hs]
  · simp only [decode, Menu.restrictSigns, ite_eq_right hs]

theorem label_eq (hk : ∀ p ∈ k, φ p ∈ h) (ho : (offset o).Supported h)
    (s : M.Label k) (x : Q → ℝ) :
    ((menu F).ratio (e.label hk ho s).val).prob x =
      (M.ratio s.val).prob (localTable φ o x) := by
  simp only [menu, label, coin, Ratio.prob, eval_project]

/-- Same return data and same local calls after applying the address map.
The initial physical history is retained in full. No injectivity is needed. -/
theorem plan_finish (x : Q → ℝ) (hk : ∀ p ∈ k, φ p ∈ h) (ho : (offset o).Supported h)
    (t : Plan P (Menu.Signs I) Y d) :
    let a := SignOracle.finish (fun y l => M.restrictSigns l (M.signs y))
      (localTable φ o x) k t
    let b := SignOracle.finish (observe F) x h (e.plan k t)
    ∃ l : List P, a.1 = l ++ k ∧ b.1 = l.map φ ++ h ∧ b.2 = a.2 := by
  induction t generalizing h k with
  | output y => exact ⟨[], rfl, rfl, rfl⟩
  | query p next ih =>
    simp only [plan, SignOracle.finish, e.decode_eq (extend hk) (keep ho)]
    obtain ⟨l, hl, hr, hy⟩ := ih
      (M.restrictSigns (p :: k) (M.signs (localTable φ o x))) (extend hk) (keep ho)
    refine ⟨l ++ [p], ?_, ?_, hy⟩
    · simpa only [List.append_assoc, List.singleton_append] using hl
    · simpa only [List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append] using hr

theorem policy_payoff (x : Q → ℝ) (g : Y → ℝ) (hk : ∀ p ∈ k, φ p ∈ h)
    (ho : (offset o).Supported h) (t : Policy P (Menu.Signs I) Y M.Label k d H) :
    Simulation.payoff (menu F) x g (e.policy hk ho t) =
      Simulation.payoff M (localTable φ o x) g t := by
  induction t generalizing h with
  | output y => rfl
  | @query k d H p next ih =>
    rw [policy, Simulation.payoff, Simulation.payoff]
    have hd := e.decode_eq (extend (p := p) hk) (keep ho) x
    unfold observe at hd
    rw [hd]
    exact ih _ _ _
  | signal s next ih =>
    rw [policy, Simulation.payoff, Simulation.payoff, e.label_eq]
    exact congrArg (mix _) (funext fun b => ih b _ _)

end Projected
end
end SFM.FiniteMenu
