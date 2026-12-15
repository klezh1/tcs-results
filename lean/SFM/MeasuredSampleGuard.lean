module

public import SFM.MeasuredSampleCompiler

/-!
# Deterministic endpoints of a ratio

At a zero or unit signal bias, feed the unique possible answer to both
continuations. The necessary signs are those of the numerator and the
slack. Their supports are already paid. This changes neither the queried
budget nor the output law and will let a support invariant transfer to
every physical path, even one using an impossible bit.
-/

@[expose] public section
namespace SFM.MeasuredSample.Guard

open Finset Kernels PolicyTrace FiniteMenu.Simulation
open scoped Classical
noncomputable section

variable {Q Y : Type} {F G : Finset (Form Q)} {h : List Q} {q b : ℕ}

def forms (F : Finset (Form Q)) :=
  F ∪ FiniteMenu.listForms fun j : ↥F × ↥F => ((FiniteMenu.menu F).ratio j).slack

theorem subset (hG : forms F ⊆ G) : F ⊆ G := (union_subset_iff.mp hG).1

def sim (hG : forms F ⊆ G) := FiniteMenu.inclusion (subset hG)

def bit (hG : forms F ⊆ G) (s : (FiniteMenu.menu F).Label h)
    (r : Menu.Signs ↥G) (u : Bool) : Bool :=
  let a : ↥G := ⟨s.val.1.val, subset hG s.val.1.property⟩
  let d : ↥G := ⟨_, (union_subset_iff.mp hG).2 (FiniteMenu.mem_listForms _ s.val)⟩
  if (r a).2 ∨ ¬(r d).1 then false else if (r d).2 then true else u

def repair (hG : forms F ⊆ G) :
    {h : List Q} → {q b : ℕ} → Tree (FiniteMenu.menu F) Y h q b →
      Menu.Signs ↥G → Tree (FiniteMenu.menu G) Y h q b
  | _, _, _, .output y, _ => .output y
  | _, _, _, .query a k, _ => .query a (fun r => repair hG (k ((sim hG).decode r)) r)
  | _, _, _, .signal s k, r =>
    .signal ((sim hG).label s) (fun u => repair hG (k (bit hG s r u)) r)

theorem safe (hG : forms F ⊆ G) (r : Menu.Signs ↥G) {ok : List Q → Y → Prop}
    {p : Tree (FiniteMenu.menu F) Y h q b} (hs : Safe ok p) :
    Safe ok (repair hG p r) := by
  induction p generalizing r with
  | output z => rw [repair]; exact hs
  | query a k ih =>
    rw [repair, Safe]
    rw [Safe] at hs
    exact fun _ => ih _ _ (hs _)
  | signal s k ih =>
    rw [repair, Safe]
    rw [Safe] at hs
    exact fun _ => ih _ _ (hs _)

variable [Fintype Q]

private theorem oriented (a d : ℝ) :
    let p := if 0 ≤ a ∧ 0 < d ∧ a ≤ d then a / d else 0
    let f := fun u : Bool => if a ≤ 0 ∨ ¬0 ≤ d - a then false else if d - a ≤ 0 then true else u
    (∀ u, 0 < branch p (f u)) ∧ ∀ g, mix p (fun u => g (f u)) = mix p g := by
  dsimp only
  by_cases hn : a ≤ 0 ∨ ¬0 ≤ d - a
  · have he : (if 0 ≤ a ∧ 0 < d ∧ a ≤ d then a / d else 0) = 0 := by
      split
      · next hv =>
        have ha := hn.resolve_right (not_not.mpr (sub_nonneg.mpr hv.2.2))
        rw [le_antisymm ha hv.1, zero_div]
      · rfl
    simp only [ite_eq_left hn, he]
    simp [branch, mix]
  have ha : 0 < a := lt_of_not_ge (fun h => hn (.inl h))
  have hd : a ≤ d := sub_nonneg.mp (not_not.mp (fun h => hn (.inr h)))
  have hpos := ha.trans_le hd
  rw [ite_eq_left ⟨ha.le, hpos, hd⟩]
  simp only [ite_eq_right hn]
  rcases hd.eq_or_lt with he | he
  · subst d
    simp [div_self ha.ne', branch, mix]
  · simp only [ite_eq_right (not_le_of_gt (sub_pos.mpr he))]
    refine ⟨?_, fun _ => trivial⟩
    intro u
    cases u
    · exact sub_pos.mpr ((div_lt_one hpos).mpr he)
    · exact div_pos ha hpos

theorem bit_spec (hG : forms F ⊆ G) (s : (FiniteMenu.menu F).Label h) (x : Q → ℝ) :
    let p := ((FiniteMenu.menu F).ratio s.val).prob x
    let v := bit hG s (FiniteMenu.observe G x h)
    (∀ u, 0 < branch p (v u)) ∧ ∀ g, mix p (fun u => g (v u)) = mix p g := by
  let t := (FiniteMenu.menu F).ratio s.val
  have hn : t.num ∈ G := subset hG s.val.1.property
  have hd : t.slack ∈ G := (union_subset_iff.mp hG).2 (FiniteMenu.mem_listForms _ s.val)
  have he : t.slack.eval x = t.den.eval x - t.num.eval x := by
    simp [Ratio.slack, Form.eval_combine, sub_eq_add_neg]
  have hb (u : Bool) : bit hG s (FiniteMenu.observe G x h) u =
      if t.num.eval x ≤ 0 ∨ ¬0 ≤ t.den.eval x - t.num.eval x then false
      else if t.den.eval x - t.num.eval x ≤ 0 then true else u := by
    change (if (FiniteMenu.observe G x h ⟨t.num, hn⟩).2 ∨
        ¬(FiniteMenu.observe G x h ⟨t.slack, hd⟩).1 then false
      else if (FiniteMenu.observe G x h ⟨t.slack, hd⟩).2 then true else u) = _
    rw [FiniteMenu.observe_form hn s.property.1,
      FiniteMenu.observe_form hd (Ratio.extra_supported s.property 0).1]
    simp only [he, decide_eq_true_eq]
  dsimp only
  simp only [hb]
  exact oriented (t.num.eval x) (t.den.eval x)

theorem payoff_eq (hG : forms F ⊆ G) (x : Q → ℝ) (g : Y → ℝ)
    (p : Tree (FiniteMenu.menu F) Y h q b) :
    payoff (FiniteMenu.menu G) x g (repair hG p (FiniteMenu.observe G x h)) =
      payoff (FiniteMenu.menu F) x g p := by
  induction p with
  | output y => rfl
  | query a k ih =>
    rw [repair, payoff, payoff, (sim hG).decode_eq]
    exact ih _
  | signal s k ih =>
    rw [repair, payoff, payoff, (sim hG).prob_eq]
    refine Eq.trans ?_ ((bit_spec hG s x).2 (fun u => payoff (FiniteMenu.menu F) x g (k u)))
    exact congrArg (mix _) (funext fun _ => ih _)

end
end SFM.MeasuredSample.Guard
