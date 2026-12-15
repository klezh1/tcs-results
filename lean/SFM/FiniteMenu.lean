module

public import SFM.Kernels

/-!
# Common finite observation lists for paid affine measurements

A finite set of forms provides every supported sign and every supported
ratio of two members. It can contain several smaller lists, including the
forms used in all branches of an adaptively selected local routine. Passing
to a larger list preserves both budgets and the exact output law of a policy
that ignores the additional signs.
-/

@[expose] public section
namespace SFM.FiniteMenu

open Finset Kernels
open scoped Classical
noncomputable section

variable {Q I J I' J' : Type} {F G : Finset (Form Q)} {h h' : List Q}

/-- The affine expression for a single table entry. -/
def entry (q : Q) : Form Q := ⟨0, fun r => if r = q then 1 else 0⟩

def const (c : ℚ) : Form Q := ⟨c, fun _ => 0⟩

@[simp] theorem eval_entry [Fintype Q] (q : Q) (x : Q → ℝ) :
    (entry q).eval x = x q := by
  simp [Form.eval, entry, apply_ite Rat.cast, ite_mul]

@[simp] theorem eval_const [Fintype Q] (c : ℚ) (x : Q → ℝ) :
    (const c).eval x = (c : ℝ) := by
  simp [Form.eval, const]

theorem entry_supported {q : Q} (hq : q ∈ h) : (entry q).Supported h := by
  intro r hr
  simp [entry, show r ≠ q from fun e => hr (e ▸ hq)]

theorem const_supported (c : ℚ) : (const c : Form Q).Supported h :=
  fun _ _ => rfl

theorem support_mono {a : Form Q} (ha : a.Supported h) (hh : ∀ q ∈ h, q ∈ h') :
    a.Supported h' := fun q hq => ha q (fun hq' => hq (hh q hq'))

def listForms {ι : Type} [Fintype ι] (f : ι → Form Q) : Finset (Form Q) :=
  univ.image f

theorem mem_listForms {ι : Type} [Fintype ι] (f : ι → Form Q) (i : ι) :
    f i ∈ listForms f := mem_image_of_mem _ (mem_univ i)

/-- The menu is chosen independently of any prior and any real table. -/
def menu (F : Finset (Form Q)) : Menu Q ↥F (↥F × ↥F) where
  form i := i.val
  ratio j := ⟨j.1.val, j.2.val⟩

theorem has_form {a : Form Q} (ha : a ∈ F) : ∃ i, (menu F).form i = a :=
  ⟨⟨a, ha⟩, rfl⟩

theorem has_ratio {a b : Form Q} (ha : a ∈ F) (hb : b ∈ F) :
    ∃ j, (menu F).ratio j = ⟨a, b⟩ :=
  ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

/-- A ratio label cannot be constructed until both supports have been paid. -/
def coin {a b : Form Q} (ha : a ∈ F) (hb : b ∈ F)
    (sa : a.Supported h) (sb : b.Supported h) : (menu F).Label h :=
  ⟨(⟨a, ha⟩, ⟨b, hb⟩), sa, sb⟩

theorem coin_prob [Fintype Q] {a b : Form Q} (ha : a ∈ F) (hb : b ∈ F)
    (sa : a.Supported h) (sb : b.Supported h) (x : Q → ℝ)
    (h₀ : 0 ≤ a.eval x) (hp : 0 < b.eval x) (hle : a.eval x ≤ b.eval x) :
    ((menu F).ratio (coin ha hb sa sb).val).prob x = a.eval x / b.eval x :=
  ite_eq_left ⟨h₀, hp, hle⟩

/-- Before compiling onto a fair tape, a policy sees just these signs. -/
def observe [Fintype Q] (F : Finset (Form Q)) (x : Q → ℝ) (h : List Q) :=
  (menu F).restrictSigns h ((menu F).signs x)

theorem observe_form [Fintype Q] {a : Form Q} (ha : a ∈ F) (sa : a.Supported h)
    (x : Q → ℝ) :
    observe F x h ⟨a, ha⟩ = (decide (0 ≤ a.eval x), decide (a.eval x ≤ 0)) :=
  ite_eq_left sa

theorem observe_congr [Fintype Q] {x y : Q → ℝ}
    (he : ∀ q ∈ h, x q = y q) : observe F x h = observe F y h :=
  (menu F).signs_congr he

theorem sign_congr [Fintype Q] {a : Form Q} (ha : a ∈ F) (sa : a.Supported h)
    {x y : Q → ℝ} (he : observe F x h = observe F y h) :
    (0 ≤ a.eval x ↔ 0 ≤ a.eval y) ∧ (a.eval x ≤ 0 ↔ a.eval y ≤ 0) := by
  have he' := congrFun he ⟨a, ha⟩
  simpa [observe_form ha sa] using he'

theorem zero_congr [Fintype Q] {a : Form Q} (ha : a ∈ F) (sa : a.Supported h)
    {x y : Q → ℝ} (he : observe F x h = observe F y h) :
    a.eval x = 0 ↔ a.eval y = 0 := by
  obtain ⟨h₁, h₂⟩ := sign_congr ha sa he
  rw [le_antisymm_iff, le_antisymm_iff, h₁, h₂]

/-- Simulation maps need only preserve the underlying forms. Repetitions
are allowed, so a smaller menu need not be embedded injectively. -/
structure Simulation (M : Menu Q I J) (N : Menu Q I' J') where
  sign : I → I'
  ratio : J → J'
  sign_eq : ∀ i, N.form (sign i) = M.form i
  ratio_eq : ∀ j, N.ratio (ratio j) = M.ratio j

def inclusion (hf : F ⊆ G) : Simulation (menu F) (menu G) where
  sign i := ⟨i.val, hf i.property⟩
  ratio j := (⟨j.1.val, hf j.1.property⟩, ⟨j.2.val, hf j.2.property⟩)
  sign_eq _ := rfl
  ratio_eq _ := rfl

/-- Include the numerators and denominators as well as the sign list. -/
def forms [Fintype I] [Fintype J] (M : Menu Q I J) :=
  listForms M.form ∪ listForms (fun j => (M.ratio j).num) ∪
    listForms (fun j => (M.ratio j).den)

def cover [Fintype I] [Fintype J] (M : Menu Q I J) (hf : forms M ⊆ F) :
    Simulation M (menu F) where
  sign i := ⟨M.form i, hf (mem_union_left _ (mem_union_left _ (mem_listForms _ i)))⟩
  ratio j := (⟨(M.ratio j).num, hf (mem_union_left _ (mem_union_right _ (mem_listForms _ j)))⟩,
    ⟨(M.ratio j).den, hf (mem_union_right _ (mem_listForms _ j))⟩)
  sign_eq _ := rfl
  ratio_eq _ := rfl

namespace Simulation

variable {M : Menu Q I J} {N : Menu Q I' J'} (e : Simulation M N)
  {Y : Type} {d H : ℕ}

def decode (r : Menu.Signs I') : Menu.Signs I := fun i => r (e.sign i)

def label (s : M.Label h) : N.Label h :=
  ⟨e.ratio s.val, by rw [e.ratio_eq]; exact s.property⟩

def lift : {h : List Q} → {d H : ℕ} → Policy Q (Menu.Signs I) Y M.Label h d H →
    Policy Q (Menu.Signs I') Y N.Label h d H
  | _, _, _, .output y => .output y
  | _, _, _, .query q k => .query q fun r => lift (k (e.decode r))
  | _, _, _, .signal s k => .signal (e.label s) fun b => lift (k b)

variable [Fintype Q]

theorem decode_eq (x : Q → ℝ) (h : List Q) :
    e.decode (N.restrictSigns h (N.signs x)) = M.restrictSigns h (M.signs x) := by
  funext i
  simp only [decode, Menu.restrictSigns, Menu.signs, e.sign_eq]

theorem prob_eq (x : Q → ℝ) (s : M.Label h) :
    (N.ratio (e.label s).val).prob x = (M.ratio s.val).prob x := by
  simp only [label, e.ratio_eq]

/-- An arbitrary payoff version also handles plans returning internal data. -/
def payoff (M : Menu Q I J) (x : Q → ℝ) (g : Y → ℝ) :
    {h : List Q} → {d H : ℕ} → Policy Q (Menu.Signs I) Y M.Label h d H → ℝ
  | _, _, _, .output y => g y
  | l, _, _, .query q k => payoff M x g (k (M.restrictSigns (q :: l) (M.signs x)))
  | _, _, _, .signal s k => mix ((M.ratio s.val).prob x) fun b => payoff M x g (k b)

theorem payoff_lift (x : Q → ℝ) (g : Y → ℝ) (p : Policy Q (Menu.Signs I) Y M.Label h d H) :
    payoff N x g (e.lift p) = payoff M x g p := by
  induction p with
  | output => rfl
  | query q k ih =>
    rw [lift, payoff, payoff, e.decode_eq]
    exact ih _
  | signal s k ih =>
    rw [lift, payoff, payoff, e.prob_eq]
    exact congrArg (mix _) (funext ih)

theorem chance_eq (legal : (Q → ℝ) → Prop) (x : {x // legal x})
    (p : Policy Q (Menu.Signs I) Q M.Label h d H) :
    chance (M.exactProblem legal) (M.exactProblem legal).prob x p =
      payoff M x.val (reward (M.exactProblem legal) x.val) p := by
  induction p with
  | output => rfl
  | query q k ih => exact ih _
  | signal s k ih => exact congrArg (mix _) (funext ih)

theorem chance_lift (legal : (Q → ℝ) → Prop) (x : {x // legal x})
    (p : Policy Q (Menu.Signs I) Q M.Label h d H) :
    chance (N.exactProblem legal) (N.exactProblem legal).prob x (e.lift p) =
      chance (M.exactProblem legal) (M.exactProblem legal).prob x p := by
  rw [chance_eq, chance_eq, e.payoff_lift]
  rfl

include e in
theorem bayes_lift (legal : (Q → ℝ) → Prop) (hb : Bayes (M.exactProblem legal) d H) :
    Bayes (N.exactProblem legal) d H := by
  intro ι _ π
  obtain ⟨m, μ, hμ⟩ := hb ι π
  let ν : Law (Policy Q (Menu.Signs I') Q N.Label [] d H) (Fin m) :=
    ⟨fun i => e.lift (μ.sample i), μ.weight, μ.nonneg, μ.total⟩
  refine ⟨m, ν, ?_⟩
  simp only [Law.mean, ν, e.chance_lift]
  exact hμ

end Simulation
end
end SFM.FiniteMenu
