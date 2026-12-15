module

public import SFM.FiniteMenuLocal

/-!
# Deterministic subroutines under a common finite menu

The same list of tests must support every possible subsequent choice.
A subroutine can carry an unobserved proposition as long as its branch
selection and output require only paid signs.
-/

@[expose] public section
namespace SFM.FiniteMenu

open Finset Kernels Transfer
open scoped Classical
noncomputable section

variable {Q O Y Z A I : Type} {d e : ℕ}

private theorem widen {B : Type} (obs : B → List Q → A) (t : Plan Q A Y d)
    (hd : d ≤ e) :
    ∃ p : Plan Q A Y e, ∀ x h, SignOracle.finish obs x h p = SignOracle.finish obs x h t := by
  induction t generalizing e with
  | output y => exact ⟨.output y, fun _ _ => rfl⟩
  | @query b q next ih =>
    cases e with
    | zero => omega
    | succ e =>
      choose p hp using fun a => ih a (Nat.le_of_succ_le_succ hd)
      exact ⟨.query q p, fun x h => hp _ x (q :: h)⟩

private theorem chain {B : Type} (obs : B → List Q → A) (t : Plan Q A Y d)
    (k : Y → Plan Q A Z e) :
    ∃ p : Plan Q A Z (d + e), ∀ x h,
      let y := SignOracle.finish obs x h t
      SignOracle.finish obs x h p = SignOracle.finish obs x y.1 (k y.2) := by
  induction t with
  | @output d y =>
    exact widen obs (k y) (Nat.le_add_left _ _)
  | @query b q next ih =>
    choose p hp using ih
    rw [Nat.succ_add]
    exact ⟨.query q p, fun x h => hp _ x (q :: h)⟩

variable [Fintype Q]

/-- All branches of the plan see just supported signs on physical values.
Preconditions and postconditions may depend on an unobserved row. -/
def Read (F : Finset (Form Q)) (x : O → Q → ℝ) (d : ℕ) (pre : O → List Q → Prop)
    (post : O → List Q → Y → Prop) : Prop :=
  ∃ p : Plan Q (Menu.Signs ↥F) Y d, ∀ o h, pre o h →
      let u := SignOracle.finish (observe F) (x o) h p
      post o u.1 u.2

namespace Read

variable {F : Finset (Form Q)} {x : O → Q → ℝ} {pre : O → List Q → Prop} {post : O → List Q → Y → Prop}
  {last : O → List Q → Z → Prop}

theorem more (t : Read F x d pre post) (hd : d ≤ e) : Read F x e pre post := by
  obtain ⟨p, hp⟩ := t
  obtain ⟨q, hq⟩ := widen (observe F) p hd
  refine ⟨q, fun o l ho => ?_⟩
  dsimp only
  rw [hq]
  exact hp o l ho

theorem bind (t : Read F x d pre post)
    (k : ∀ y, Read F x e (fun o h => post o h y) last) :
    Read F x (d + e) pre last := by
  obtain ⟨p, hp⟩ := t
  unfold Read at k
  choose a ha using k
  obtain ⟨q, hq⟩ := chain (observe F) p a
  refine ⟨q, fun o l ho => ?_⟩
  dsimp only
  rw [hq]
  exact ha _ _ _ (hp o l ho)

/-- Monotone side conditions such as a paid address can be carried through
a whole subroutine without explicitly copying them into its output. -/
theorem strengthen {start : O → List Q → Prop} {stop : O → List Q → Y → Prop}
    (t : Read F x d pre post) (hin : ∀ o h, start o h → pre o h)
    (hout : ∀ o h l y, start o h → (∀ q ∈ h, q ∈ l) → post o l y → stop o l y) :
    Read F x d start stop := by
  obtain ⟨p, hp⟩ := t
  exact ⟨p, fun o l ho => hout _ _ _ _ ho (finish_contains _ _ _ p) (hp o l (hin _ _ ho))⟩

theorem output (y : Y) (hy : ∀ o h, pre o h → post o h y) :
    Read F x d pre post :=
  ⟨.output y, hy⟩

theorem map (t : Read F x d pre post) (f : Y → Z)
    (hf : ∀ o h y, post o h y → last o h (f y)) :
    Read F x d pre last := by
  have h := t.bind (last := last) (e := 0) fun y => output (f y) (fun o l => hf o l y)
  exact h

theorem tabulate [Inhabited Y] [Fintype I]
    (P : I → O → List Q → Y → Prop)
    (hm : ∀ o h l, (∀ q ∈ h, q ∈ l) → pre o h → pre o l)
    (hp : ∀ i o h l y, (∀ q ∈ h, q ∈ l) → P i o h y → P i o l y)
    (t : ∀ i, Read F x d pre (P i)) :
    Read F x (Fintype.card I * d) pre (fun o h (u : I → Y) => ∀ i, P i o h (u i)) := by
  suffices h : ∀ S : Finset I, Read F x (S.card * d) pre
      (fun o h (u : I → Y) => pre o h ∧ ∀ i ∈ S, P i o h (u i)) by
    apply (h univ).strengthen (fun _ _ e => e)
    exact fun _ _ _ _ _ _ hu i => hu.2 i (mem_univ _)
  intro S
  induction S using Finset.induction_on with
  | empty => exact output (fun _ => default) (fun o l ho => ⟨ho, by simp⟩)
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul]
    apply ih.bind
    intro u
    let update := fun y : Y => Function.update u i y
    apply ((t i).strengthen (start := fun o h => pre o h ∧ ∀ j ∈ S, P j o h (u j))
      (stop := fun o h y => pre o h ∧ (∀ j ∈ S, P j o h (u j)) ∧ P i o h y)
      (fun _ _ a => a.1) (fun o h l y a b c =>
        ⟨hm _ _ _ b a.1, fun j hj => hp j _ _ _ _ b (a.2 j hj), c⟩)).map update
    intro o l y a
    refine ⟨a.1, fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · simpa only [update, Function.update_self] using a.2.2
    have hne : j ≠ i := fun he => hi (he ▸ hj)
    simpa only [update, Function.update_of_ne hne] using a.2.1 j hj

end Read
end
end SFM.FiniteMenu

