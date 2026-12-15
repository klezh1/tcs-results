module

public import SFM.FiniteMenuLocal

/-!
# Deterministic subroutines under a common finite menu

A subroutine is correct on a specified set of rows and paid histories.
The list of tests is fixed before knowing the row or the history, and
extra tests in the common menu may be ignored. Thus a continuation can
be selected by any finite witness, including a table of earlier winners.
-/

@[expose] public section
namespace SFM.SlabLocal

open Finset Kernels Transfer FiniteMenu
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
def CanRead (x : O → Q → ℝ) (d : ℕ) (pre : O → List Q → Prop)
    (post : O → List Q → Y → Prop) : Prop :=
  ∃ L : Finset (Form Q), ∀ F : Finset (Form Q), L ⊆ F →
    ∃ p : Plan Q (Menu.Signs ↥F) Y d, ∀ o h, pre o h →
      let u := SignOracle.finish (observe F) (x o) h p
      post o u.1 u.2

namespace CanRead

variable {x : O → Q → ℝ} {pre : O → List Q → Prop} {post : O → List Q → Y → Prop}
  {last : O → List Q → Z → Prop}

theorem more (t : CanRead x d pre post) (hd : d ≤ e) : CanRead x e pre post := by
  obtain ⟨L, h⟩ := t
  refine ⟨L, fun F hF => ?_⟩
  obtain ⟨p, hp⟩ := h F hF
  obtain ⟨q, hq⟩ := widen (observe F) p hd
  refine ⟨q, fun o l ho => ?_⟩
  dsimp only
  rw [hq]
  exact hp o l ho

theorem bind [Fintype Y] (t : CanRead x d pre post)
    (k : ∀ y, CanRead x e (fun o h => post o h y) last) :
    CanRead x (d + e) pre last := by
  obtain ⟨L, h⟩ := t
  unfold CanRead at k
  choose M g using k
  refine ⟨L ∪ univ.biUnion M, fun F hF => ?_⟩
  obtain ⟨p, hp⟩ := h F (fun _ ha => hF (mem_union_left _ ha))
  choose a ha using fun y => g y F (fun _ ht =>
    hF (mem_union_right _ (mem_biUnion.mpr ⟨y, mem_univ _, ht⟩)))
  obtain ⟨q, hq⟩ := chain (observe F) p a
  refine ⟨q, fun o l ho => ?_⟩
  dsimp only
  rw [hq]
  exact ha _ _ _ (hp o l ho)

/-- Monotone side conditions such as a paid address can be carried through
a whole subroutine without explicitly copying them into its output. -/
theorem strengthen {start : O → List Q → Prop} {stop : O → List Q → Y → Prop}
    (t : CanRead x d pre post) (hin : ∀ o h, start o h → pre o h)
    (hout : ∀ o h l y, start o h → (∀ q ∈ h, q ∈ l) → post o l y → stop o l y) :
    CanRead x d start stop := by
  obtain ⟨L, h⟩ := t
  refine ⟨L, fun F hF => ?_⟩
  obtain ⟨p, hp⟩ := h F hF
  exact ⟨p, fun o l ho => hout _ _ _ _ ho (finish_contains _ _ _ p) (hp o l (hin _ _ ho))⟩

theorem output (y : Y) (hy : ∀ o h, pre o h → post o h y) :
    CanRead x d pre post :=
  ⟨∅, fun _ _ => ⟨.output y, hy⟩⟩

theorem map [Fintype Y] (t : CanRead x d pre post) (f : Y → Z)
    (hf : ∀ o h y, post o h y → last o h (f y)) :
    CanRead x d pre last := by
  have h := t.bind (last := last) (e := 0) fun y => output (f y) (fun o l => hf o l y)
  exact h

theorem tabulate [Inhabited Y] [Fintype Y] [Fintype I]
    (P : I → O → List Q → Y → Prop)
    (hm : ∀ o h l, (∀ q ∈ h, q ∈ l) → pre o h → pre o l)
    (hp : ∀ i o h l y, (∀ q ∈ h, q ∈ l) → P i o h y → P i o l y)
    (t : ∀ i, CanRead x d pre (P i)) :
    CanRead x (Fintype.card I * d) pre (fun o h (u : I → Y) => ∀ i, P i o h (u i)) := by
  suffices h : ∀ S : Finset I, CanRead x (S.card * d) pre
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

end CanRead
end
end SFM.SlabLocal
