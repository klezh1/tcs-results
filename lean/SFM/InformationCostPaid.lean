module

public import SFM.InformationCostBoundaries

/-!
# Monotonicity of public state along a batch

The set of supported rows shrinks and every paid address remains
present along the whole transcript, including intermediate visits.
-/

@[expose] public section
namespace SFM.InformationCost.Macro
open Finset Prior
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] (P : Kernels.Problem Ω Code Q A R Y S)
    (M : Macro ι Q R Y B σ τ S) (π : Kernels.Law Ω ι) (z : σ)

theorem row_mono (l w : List (Letter R B)) (i : ι)
    (hi : 0 < (M.here P π z (l ++ w)).weight i) : 0 < (M.here P π z l).weight i := by
  rw [here, Rule.read_weight, Machine.weights_append] at hi
  rw [here, Rule.read_weight]
  exact pos_of_mul_pos_left hi (Machine.likelihood_nonneg _ _ _ _ _ _ _)

theorem paid_mono (l w : List (Letter R B)) :
    (M.here P π z l).paid ⊆ (M.here P π z (l ++ w)).paid := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w e ih =>
    rw [← List.append_assoc]
    refine List.Subset.trans ih ?_
    unfold here
    rw [Rule.read_snoc]
    let s := (M.rule P π.sample).read P π (.ready z) (l ++ w)
    change s.paid ⊆ ((M.rule P π.sample).step s).action.paid
    cases ((M.rule P π.sample).step s).action <;> simp [Action.paid]

/-- A positive proper prefix has already posted the precise addresses
of that prefix of the committed batch. -/
theorem inspect_paid (l : List (Letter R B)) (hl : (M.here P π z l).positive)
    (w : List (Letter R B)) (hw : (M.here P π z (l ++ w)).positive)
    (hk : w.length ≤ (M.current (M.here P π z l) hl).length) :
    let s := M.here P π z l
    let p := M.current s hl
    (M.here P π z (l ++ w)).paid = (p.last P π.sample s w).paid := by
  induction w generalizing l with
  | nil => rw [List.append_nil]; rfl
  | cons e w ih =>
    let s := M.here P π z l
    let p := M.current s hl
    let r := l ++ [e]
    let u := M.here P π z r
    have he : l ++ (e :: w) = r ++ w := by simp [r]
    have hu : u = repack (p.after P π.sample s e) (p.next P π.sample s e) := by
      unfold u r here
      rw [Rule.read_snoc]
      exact M.commit P π.sample _ hl e
    have hp : u.positive := M.supported P π z r w (by rwa [← he])
    change (M.here P π z _).paid = (p.last P π.sample s (e :: w)).paid
    rw [he]
    change (e :: w).length ≤ p.remaining + 1 at hk
    rw [List.length_cons] at hk
    by_cases hf : p.remaining = 0
    · have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hw0, List.append_nil, Plan.last_one]
      change u.paid = _
      rw [hu]
      rfl
    have hu' : u.data = .busy (p.tail e) := by
      rw [hu, Plan.next, ite_eq_right hf]
      rfl
    have hc : M.current u hp = p.tail e := by rw [current,hu']
    have hi := ih r hp (by rwa [← he]) (by
      change w.length ≤ (M.current u hp).length
      rw [hc]
      simp only [Plan.length,Plan.tail]
      omega)
    dsimp only at hi
    change M.current (M.here P π z r) hp = p.tail e at hc
    rw [hc] at hi
    change _ = ((p.tail e).last P π.sample u w).paid at hi
    rw [hu] at hi
    rw [Plan.last_cons]
    exact hi

theorem paid_ready (l : List (Letter R B)) (r : State ι Q σ)
    (hl : M.here P π z l = start r) (hr : r.positive)
    (w : List (Letter R B)) (hw : (M.here P π z (l ++ w)).positive)
    (hk : w.length ≤ (M.offer r hr).length) :
    (M.here P π z (l ++ w)).paid = ((M.offer r hr).last P π.sample r w).paid ∧
    (M.here P π z (l ++ w)).paid.length = r.paid.length + (M.offer r hr).calls r w := by
  have hp := M.supported P π z l w hw
  have hc := M.current_of_start hl hp hr
  have hh := M.inspect_paid P π z l hp w hw (hc.symm ▸ hk)
  dsimp only at hh
  rw [hc,hl] at hh
  rw [hh]
  exact ⟨rfl,(M.offer r hr).paid P π.sample r w⟩

end
end SFM.InformationCost.Macro
