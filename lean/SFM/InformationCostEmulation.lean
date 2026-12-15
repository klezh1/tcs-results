module

public import SFM.InformationCostPlan

/-!
# Law of the committed batch

Agreement is needed only for the initially supported rows. A zero
probability letter kills that row. Positive letters keep the posterior
well defined, so the next action is always the committed action on the
branches that matter.
-/

@[expose] public section
namespace SFM.InformationCost.Macro
open Finset Prior Resample
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι]
    (P : Kernels.Problem Ω Code Q A R Y S) (x : ι → Ω)
    (M : Macro ι Q R Y B σ τ S)

private theorem next_positive (s : State ι Q (Mode ι Q R Y B σ τ S)) (hs : s.positive)
    (i : ι) (hi : 0 < s.weight i) (e : Letter R B)
    (he : 0 < ((M.current s hs).first s).prob P x i e) :
    let u := ((M.current s hs).decision P x s).advance P x e
    u.positive ∧ 0 < u.weight i := by
  intro u
  have hw (j : ι) : 0 ≤ u.weight j :=
    mul_nonneg (hs.1 _) (((M.current s hs).first s).nonneg P x j e)
  have h : 0 < u.weight i := mul_pos hi he
  exact ⟨⟨hw,h.trans_le (single_le_sum (fun j _ => hw j) (mem_univ i))⟩,h⟩

/-- Both the charge and the continuation are identified, even on a
supported word that incurs a virtual failure. -/
theorem emulate (s : State ι Q (Mode ι Q R Y B σ τ S)) (hs : s.positive)
    (i : ι) (hi : 0 < s.weight i) (l : List (Letter R B))
    (hl : l.length = (M.current s hs).length) :
    let F := (M.rule P x).machine P x
    let p := M.current s hs
    F.likelihood P x s s.paid i l = p.pilot.likelihood P x p.localState s.paid i l ∧
      (0 < F.likelihood P x s s.paid i l →
        F.calls s s.paid l = p.calls s l ∧
        (F.passes s s.paid l ↔ p.passes s l) ∧
        (F.finish s s.paid l).1 = start (p.finish P x s l)) := by
  let F := (M.rule P x).machine P x
  induction l generalizing s with
  | nil => simp [Plan.length] at hl
  | cons e l ih =>
    let p := M.current s hs
    let u := (p.decision P x s).advance P x e
    have act : F.act s s.paid = p.first s := by
      rw [show F = _ from rfl, Rule.machine_act, M.step P x _ hs]
      rfl
    have upd : F.update s e = u := by
      change ((M.rule P x).step s).advance P x e = u
      rw [M.step P x _ hs]
    have hl' : l.length = p.remaining := Nat.succ.inj hl
    dsimp only
    change F.likelihood P x s s.paid i (e :: l) = p.pilot.likelihood P x p.localState
      s.paid i (e :: l) ∧ (0 < F.likelihood P x s s.paid i (e :: l) →
      F.calls s s.paid (e :: l) = p.calls s (e :: l) ∧
      (F.passes s s.paid (e :: l) ↔ p.passes s (e :: l)) ∧
      (F.finish s s.paid (e :: l)).1 = start (p.finish P x s (e :: l)))
    rw [Machine.likelihood, Machine.likelihood, Machine.calls, Machine.passes, Machine.finish,
      act, upd, p.calls_cons P x, p.passes_cons P x]
    rcases ((p.first s).nonneg P x i e).eq_or_lt with h | h
    · change _ = (p.first s).prob P x i e * _ ∧ _
      simp only [← h, zero_mul, lt_self_iff_false, false_implies, and_self]
    have hu := M.next_positive P x s hs i hi e h
    cases l with
    | nil =>
      have hp : p.remaining = 0 := hl'.symm
      refine ⟨rfl, fun _ => ⟨rfl, Iff.rfl, ?_⟩⟩
      change u = start (p.finish P x s [e])
      rw [Plan.finish_one, show u = _ from p.advance P x s e, Plan.next, ite_eq_left hp]
      rfl
    | cons a l =>
      have hp : p.remaining ≠ 0 := by rw [← hl', List.length_cons]; omega
      have hc : M.current u hu.1 = p.tail e := by
        have he : u.data = .busy (p.tail e) := by
          change p.next P x s e = _
          rw [Plan.next, ite_eq_right hp]
        rw [current, he]
      have hr := ih u hu.1 hu.2 (by
        rw [hc]
        simp only [Plan.length, Plan.tail, ← hl', List.length_cons, Nat.add_sub_cancel])
      dsimp only at hr
      rw [hc] at hr
      refine ⟨congrArg ((p.first s).prob P x i e * ·) hr.1, fun hh => ?_⟩
      have ht : 0 < F.likelihood P x u u.paid i (a :: l) :=
        pos_of_mul_pos_right hh h.le
      obtain ⟨ha,hb,hc'⟩ := hr.2 ht
      rw [Plan.finish_cons]
      exact ⟨congrArg ((p.first s).calls + ·) ha, and_congr_right (fun _ => hb), hc'⟩

theorem trial [Fintype R] (s : State ι Q (Mode ι Q R Y B σ τ S)) (hs : s.positive) :
    let p := M.current s hs
    trialLaw P x ((M.rule P x).machine P x) s s.paid (s.rows hs) p.length =
      trialLaw P x p.pilot p.localState s.paid (s.rows hs) p.length := by
  dsimp only
  unfold trialLaw
  congr 1
  funext a
  rcases (hs.1 a.1).eq_or_lt with h | h
  · simp only [State.rows, ← h, zero_div, zero_mul]
  exact congrArg ((s.rows hs).p a.1 * ·)
    (M.emulate P x s hs a.1 h (List.ofFn a.2) (List.length_ofFn)).1

end
end SFM.InformationCost.Macro
