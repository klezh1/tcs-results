module

public import SFM.SlabLocalPlans
public import SFM.SlabLocalPair

/-!
# Measuring the sign base inside one slab

The base uses the minor at the beginning of each atom, not the minor
at the beginning of the entire slab. Four constrained minima per label
suffice. A witness is four physical addresses and all four are paid.
-/

@[expose] public section
namespace SFM.SlabLocal

open Finset Kernels Transfer FiniteMenu Slab Interleave
open scoped Classical
noncomputable section

variable {Q O α ι σ β : Type} [Fintype α] [Fintype ι]
  [DecidableEq α] [DecidableEq ι] [LinearOrder β]
  {D : Layout α ι σ} {r : α ↪ β}

omit [Fintype α] [Fintype ι] [DecidableEq ι] in
theorem atom_position (A : ι → Finset α) (r : α ↪ β) (P : Finset α) (l : List ι)
    {i : α} (hi : i ∈ cover A l) :
    ∃ B C : Finset α, ∃ h : i ∈ C, C ⊆ cover A l ∧
      ∀ (f : Finset α → ℝ) (b : α → ℝ), IsLift A r f b P l →
        b i = atomBase r f B C ⟨i, h⟩ := by
  induction l generalizing P with
  | nil => simp [Interleave.cover] at hi
  | cons a l ih =>
    rcases mem_union.mp hi with ha | hl
    · exact ⟨P, A a, ha, subset_union_left, fun _ _ h => (show _ ∧ _ from h).1 ⟨i, ha⟩⟩
    · obtain ⟨B, C, h, hs, hb⟩ := ih (P ∪ A a) hl
      exact ⟨B, C, h, hs.trans subset_union_right, fun f b h' => hb f b (show _ ∧ _ from h').2⟩

/-- Number of calls for one normalized minimum including its offset
and a final query at an attaining address. -/
def calls (m : ℕ) := (m + 1) * (m ^ 2 + 1) + 2

theorem calls_mono : Monotone calls := by
  intro a b h
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right h 1)
    (Nat.add_le_add_right (Nat.pow_le_pow_left h 2) 1)) 2

variable [Fintype Q] (x : O → Q → ℝ) (φ : Finset α → Q) (V : O → Visit D r)

/-- A row realizes the normalized table through a fixed physical
address map. It can include arbitrary other unobserved data. -/
def Realizes (φ : Finset α → Q) (x : Q → ℝ) (v : Visit D r) :=
  ∀ S, v.f S = x (φ S) - x (φ ∅)

/-- Compute one upper or lower envelope value at any fixed local set. -/
theorem measure_target (B C : Finset α) (u : SignOracle.Task C) :
    CanRead x (calls C.card) (fun o _ => Realizes φ (x o) (V o))
      (fun o h q => q ∈ h ∧ x o q - x o (φ B) =
        SignOracle.target (SignBase.minor (inclusion C) (V o).f B) u) := by
  let : Fintype (SignMenu.Index C) := Fintype.ofFinite _
  let a (S : Finset C) := φ (B ∪ (SignOracle.project u S).map (inclusion C))
  let M := SignMenu.menu C
  refine ⟨projections Q (forms M), fun F hF => ?_⟩
  obtain ⟨p, hp⟩ := SignMenu.cubic_plan C
  let e := Projected.of_subset M a (some (φ B)) hF
  let t := e.plan [] p
  rw [calls, ← Fintype.card_coe C]
  refine ⟨.query (φ B) (fun _ => appendQuery a (fun S _ => a S) t), fun o h ho => ?_⟩
  let g := SignBase.minor (inclusion C) (V o).f B
  have ha : localTable a (some (φ B)) (x o) = g ∘ SignOracle.project u := by
    funext S
    rw [local_some, Function.comp_apply]
    unfold a g SignBase.minor
    rw [ho _, ho _]
    ring
  have hg : IsSubmodular (g ∘ SignOracle.project u) :=
    SignOracle.project_submodular (SignBase.minor_submodular _ (V o).submodular _) _
  obtain ⟨_, _, _, he⟩ := e.plan_finish (k := []) (h := φ B :: h) (x o) (by simp)
    (offset_paid List.mem_cons_self) p
  rw [ha, SignOracle.finish_run (obs := fun y l => M.restrictSigns l (M.signs y))] at he
  dsimp only
  rw [SignOracle.finish, finish_append]
  dsimp only
  refine ⟨List.mem_cons_self, ?_⟩
  rw [← local_some a, ha, show (SignOracle.finish (observe F) (x o) (φ B :: h) t).2 = _ from he]
  exact SignOracle.projected_minimum u (hp _ hg)

/-- A compact code for the four physical witnesses of a price. -/
abbrev Price (Q : Type) := Bool × Bool → Q

def amount (c : Price Q) :=
  (difference (c (true,true)) (c (false,true))).combine
    (difference (c (true,false)) (c (false,false))) 1 1

def PricePaid (x : Q → ℝ) (h : List Q) (c : Price Q) (b : ℝ) :=
  (amount c).Supported h ∧ (amount c).eval x = b

theorem measure_coordinate (s : σ) (i : D.region s) :
    CanRead x (4 * calls (D.region s).card) (fun o _ => Realizes φ (x o) (V o))
      (fun o h c => PricePaid (x o) h c ((V o).b i)) := by
  let : Inhabited Q := ⟨φ ∅⟩
  obtain ⟨B, C, h, hs, hb⟩ := atom_position D.A r (D.start s) (D.atoms s) i.property
  let j : C := ⟨i, h⟩
  let R := (inclusion C).trans r
  let T := univ.filter fun z : C => R z < R j
  let t (b : Bool × Bool) : SignOracle.Task C := (b.2, if b.1 then insert j T else T)
  let P (b : Bool × Bool) (o : O) (l : List Q) (q : Q) := q ∈ l ∧
    x o q - x o (φ B) = SignOracle.target (SignBase.minor (inclusion C) (V o).f B) (t b)
  have hp := CanRead.tabulate (x := x) (pre := fun o _ => Realizes φ (x o) (V o))
    P (fun _ _ _ _ h => h) (fun _ _ _ _ _ he hp => ⟨he _ hp.1, hp.2⟩)
    (fun b => (measure_target x φ V B C (t b)).more (calls_mono (card_le_card hs)))
  rw [Fintype.card_prod, Fintype.card_bool] at hp
  apply hp.strengthen (fun _ _ he => he)
  intro o _ l c _ _ hc
  constructor
  · exact Form.combine_supported
      (difference_supported (hc (true,true)).1 (hc (false,true)).1)
      (difference_supported (hc (true,false)).1 (hc (false,false)).1) _ _
  · rw [hb _ _ (D.region_lift (V o).lift s), atomBase, SignBase.canonical_split, amount,
      Form.eval_combine, eval_difference, eval_difference, Rat.cast_one, one_mul, one_mul]
    have h₁ := (hc (true,true)).2
    have h₂ := (hc (false,true)).2
    have h₃ := (hc (true,false)).2
    have h₄ := (hc (false,false)).2
    simp only [SignBase.greedyOn, t, T, R, j, Bool.false_eq_true, ↓reduceIte,
      SignOracle.target] at h₁ h₂ h₃ h₄ ⊢
    linarith only [h₁,h₂,h₃,h₄]

theorem measure_prices (s : σ) :
    CanRead x ((D.region s).card * (4 * calls (D.region s).card))
      (fun o _ => Realizes φ (x o) (V o))
      (fun o h (c : D.region s → Price Q) => ∀ i, PricePaid (x o) h (c i) ((V o).b i)) := by
  let : Inhabited Q := ⟨φ ∅⟩
  have hp := CanRead.tabulate (x := x) (pre := fun o _ => Realizes φ (x o) (V o))
    (I := ↥(D.region s)) (Y := Price Q)
    (fun i o h c => PricePaid (x o) h c ((V o).b i))
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ he hp => ⟨support_mono hp.1 he, hp.2⟩)
    (measure_coordinate x φ V s)
  rw [Fintype.card_coe] at hp
  exact hp

end
end SFM.SlabLocal
