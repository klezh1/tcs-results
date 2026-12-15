module

public import SFM.InformationCostSchedule

/-!
# Inspecting a prefix of a committed plan

A supported partial word has the very weights computed by the local
machine. Before its final letter it cannot be another public boundary.
This allows the host to reconstruct intermediate weights when it records
the completed batch.
-/

@[expose] public section
namespace SFM.InformationCost.Macro
open Finset Prior
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] (P : Kernels.Problem Ω Code Q A R Y S)
    (M : Macro ι Q R Y B σ τ S) (π : Kernels.Law Ω ι) (z : σ)

theorem supported (l w : List (Letter R B)) (hw : (M.here P π z (l ++ w)).positive) :
    (M.here P π z l).positive := by
  induction w using List.reverseRecOn with
  | nil => simpa using hw
  | append_singleton w e ih =>
    rw [← List.append_assoc] at hw
    unfold here at hw
    rw [Rule.read_snoc] at hw
    have hn (i : ι) : 0 ≤ (M.here P π z (l ++ w)).weight i := by
      rw [here, Rule.read_weight]
      exact Machine.weights_nonneg _ _ _ _ _ _
    exact ih (((M.rule P π.sample).step _).parent P π e hn hw).1

theorem supported_take (l w : List (Letter R B)) (hw : (M.here P π z (l ++ w)).positive)
    (j : ℕ) : (M.here P π z (l ++ w.take j)).positive := by
  apply M.supported P π z _ (w.drop j)
  rwa [List.append_assoc, List.take_append_drop]

theorem inspect (l : List (Letter R B)) (hl : (M.here P π z l).positive)
    (w : List (Letter R B)) (hw : (M.here P π z (l ++ w)).positive)
    (hk : w.length ≤ (M.current (M.here P π z l) hl).length) :
    let s := M.here P π z l
    let p := M.current s hl
    let v := M.here P π z (l ++ w)
    v.weight = (p.last P π.sample s w).weight ∧
    (0 < w.length → w.length < p.length → ∃ q, v.data = .busy q) ∧
    (w.length = p.length → v = start (p.finish P π.sample s w)) := by
  induction w generalizing l with
  | nil =>
    dsimp only
    simp [Plan.last, Machine.likelihood, Plan.length]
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
    change (M.here P π z _).weight = (p.last P π.sample s (e :: w)).weight ∧
      (0 < _ → _ < p.length → ∃ q, (M.here P π z (l ++ e :: w)).data = .busy q) ∧
      (_ = p.length → M.here P π z (l ++ e :: w) = start (p.finish P π.sample s (e :: w)))
    rw [he]
    change (e :: w).length ≤ p.remaining + 1 at hk
    rw [List.length_cons] at hk ⊢
    by_cases hf : p.remaining = 0
    · have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst w
      rw [List.append_nil, Plan.last_one, Plan.finish_one, List.length_nil]
      change u.weight = _ ∧ (0 < 0+1 → 0+1 < p.length → ∃ q, u.data = .busy q) ∧
        (0+1 = p.length → u = _)
      rw [hu, Plan.next, ite_eq_left hf]
      exact ⟨rfl, fun _ h => False.elim (by simp [Plan.length,hf] at h), fun _ => rfl⟩
    have hu' : u.data = .busy (p.tail e) := by
      rw [hu, Plan.next, ite_eq_right hf]
      rfl
    have hc : M.current u hp = p.tail e := by rw [current, hu']
    have ht : (p.tail e).length + 1 = p.length := by
      simp only [Plan.length, Plan.tail]
      omega
    have hi := ih r hp (by rwa [← he]) (by
      change w.length ≤ (M.current u hp).length
      rw [hc]
      change _ = p.remaining + 1 at ht
      omega)
    dsimp only at hi
    change M.current (M.here P π z r) hp = p.tail e at hc
    rw [hc] at hi
    rw [Plan.last_cons, Plan.finish_cons]
    refine ⟨?_, ?_, ?_⟩
    · have ht' := hi.1
      change _ = ((p.tail e).last P π.sample u w).weight at ht'
      rw [hu] at ht'
      exact ht'
    · intro _ hlt
      by_cases h0 : w = []
      · rw [h0, List.append_nil]
        exact ⟨_, hu'⟩
      · exact hi.2.1 (List.length_pos_iff.mpr h0) (by omega)
    · intro hlast
      have hfin := hi.2.2 (by omega)
      change _ = start ((p.tail e).finish P π.sample u w) at hfin
      rw [hu] at hfin
      exact hfin

end
end SFM.InformationCost.Macro
