module

public import SFM.PriorBoardPolicy
public import SFM.InformationCostPath

/-!
# Adjacent ready visits in an actual program

Every positive action is completed on the schedule declared at its
launch. The successor and predecessor lemmas below retain the actual
word, and certify every strict interior tick as busy.
-/

@[expose] public section
namespace SFM.Prior.Control.Program
open Finset Budget RestrictionAudit InformationCost Information
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}
    {I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J}
    (F : Program T ι B H M) (π : Input n ι)

abbrev World (ι I B : Type) (T : ℕ) := Point ι (Reply I) B T

abbrev atTime (t : ℕ) (a : World ι I B T) :=
  read (P M) (F.run π) π t a

abbrev At (a : World ι I B T) (t : ℕ) (r : Node T ι H) :=
  liveAt (P M) (F.run π) π (instant (P M) (F.run π) π t) a r

def Inside (a : World ι I B T) (t : ℕ) := ∃ p, (F.atTime π t a).data = .busy p

structure Adjacent (a : World ι I B T) (i j : ℕ) (r v : Node T ι H) : Prop where
  first : F.At π a i r
  last : F.At π a j v
  word : ∃ w, (F r).supports π r w ∧ v = (F r).finish π r w ∧ j = i + w.length
  busy : ∀ k, i < k → k < j → F.Inside π a k

variable {F π} {s : Scale} {A : Review T ι H}
    {a : World ι I B T} {i j : ℕ} {r u : Node T ι H}

theorem Adjacent.later (h : F.Adjacent π a i j r u) : i < j := by
  obtain ⟨w,hw,_,rfl⟩ := h.word
  rw [hw.1]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

omit [Fintype I] in
theorem Inside.not_ready (h : F.Inside π a i) (he : F.atTime π i a = Macro.start r) : False := by
  obtain ⟨p,hp⟩ := h
  rw [he] at hp
  cases hp

namespace Valid
variable (V : F.Valid A s π)
include V

theorem next_visit (v : F.At π a i r) (hi : i < T) :
    ∃ j u, F.Adjacent π a i j r u := by
  let z := blank T ι H
  let X := List.ofFn a.2
  let d := (F r).plan.length
  let w (k : ℕ) := (X.drop i).take k
  let l := X.take i
  have hh : i + d ≤ T :=
    (V.maintains i hi r (v.invariant V.start.1 V.maintains) v.positive).1
  have hl : (F.run π).here (P M) π z l = Macro.start r := v.state
  have hw (k : ℕ) (hk : k ≤ d) : (w k).length = k := by
    rw [show w k = _ from rfl, List.length_take, List.length_drop,
      show X.length = T from List.length_ofFn, min_eq_left (by omega)]
  have hr (k : ℕ) : F.atTime π (i+k) a = (F.run π).here (P M) π z (l ++ w k) := by
    unfold atTime read Macro.node
    rw [List.take_add]
  have hp (k : ℕ) (hk : k ≤ d) : ((F.run π).here (P M) π z (l ++ w k)).positive := by
    rw [← hr]
    exact ((F.run π).rule (P M) π.sample).read_positive (P M) π (.ready z) a
      (by omega : i+k ≤ T) v.support
  have hv (k : ℕ) (hk : k ≤ d) := (F.run π).inspect_ready (P M) π z l r hl v.positive
    (w k) (hp k hk) ((hw k hk).le.trans hk)
  have he : F.atTime π (i+d) a = Macro.start ((F r).finish π r (w d)) :=
    (hr d).trans ((hv d le_rfl).2.2 (hw d le_rfl))
  have hq : ((F r).finish π r (w d)).positive := by
    have h := hp d le_rfl
    rw [← hr, he] at h
    exact h
  refine ⟨i+d, _, v, ⟨v.support,hh,he⟩, ⟨w d,⟨hw d le_rfl,hq⟩,rfl,
    by rw [hw d le_rfl]⟩, ?_⟩
  intro k hki hkd
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hki.le
  unfold Inside
  rw [hr]
  have h := hw b (by omega)
  exact (hv b (by omega)).2.1 (by omega) (h.trans_lt (by omega : b < d))

theorem previous_visit (v : F.At π a j u) (hj : 0 < j) :
    ∃ i r, F.Adjacent π a i j r u := by
  let prior (t : ℕ) := t < j ∧ ∃ b, F.atTime π t a = Macro.start b
  have h₀ : prior 0 := ⟨hj, State.initial π (blank T ι H), rfl⟩
  let i := Nat.findGreatest prior j
  obtain ⟨hi,r,hr⟩ := (show prior i from Nat.findGreatest_spec (Nat.zero_le j) h₀)
  have hjT : j ≤ T := v.time
  have vi : F.At π a i r := ⟨v.support,hi.le.trans hjT,hr⟩
  obtain ⟨k,b,h⟩ := V.next_visit vi (hi.trans_le hjT)
  rcases lt_trichotomy k j with h' | h' | h'
  · have hk : prior k := ⟨h',b,h.last.state⟩
    exact (h.later.not_ge (Nat.le_findGreatest h'.le hk)).elim
  · subst k
    have hu : b = u := Macro.start_inj (h.last.state.symm.trans v.state)
    exact ⟨i,r,hu ▸ h⟩
  · exact ((h.busy j hi h').not_ready v.state).elim

end Valid
end
end SFM.Prior.Control.Program
