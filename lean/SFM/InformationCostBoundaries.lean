module

public import SFM.InformationCostInspect

/-!
# Induction at actual public boundaries

The invariant can mention the whole prefix and the starting state of
the next plan. Its inductive step is required only on positive paths
that really complete that plan.
-/

@[expose] public section
namespace SFM.InformationCost.Macro
open Finset Prior
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] (P : Kernels.Problem Ω Code Q A R Y S)
    (M : Macro ι Q R Y B σ τ S) (π : Kernels.Law Ω ι) (z : σ)

theorem current_of_start {u : State ι Q (Mode ι Q R Y B σ τ S)} {r : State ι Q σ}
    (he : u = start r) (hu : u.positive) (hr : r.positive) :
    M.current u hu = M.offer r hr := by subst u; rfl

theorem inspect_ready (l : List (Letter R B)) (r : State ι Q σ)
    (hl : M.here P π z l = start r) (hr : r.positive)
    (w : List (Letter R B)) (hw : (M.here P π z (l ++ w)).positive)
    (hk : w.length ≤ (M.offer r hr).length) :
    let p := M.offer r hr
    let v := M.here P π z (l ++ w)
    v.weight = (p.last P π.sample r w).weight ∧
    (0 < w.length → w.length < p.length → ∃ q, v.data = .busy q) ∧
    (w.length = p.length → v = start (p.finish P π.sample r w)) := by
  have hu := M.supported P π z l w hw
  have hc := M.current_of_start hl hu hr
  have h := M.inspect P π z l hu w hw (by rw [hc]; exact hk)
  dsimp only at h
  rw [hc,hl] at h
  exact h

omit [Fintype ι] in
theorem start_inj {u v : State ι Q σ}
    (he : start (R := R) (Y := Y) (B := B) (τ := τ) (S := S) u = start v) :
    u = v := by
  rcases u with ⟨a,b,c⟩
  rcases v with ⟨d,e,f⟩
  simpa [start, repack] using he

theorem boundaries (I : List (Letter R B) → State ι Q σ → Prop)
    (initial : I [] (State.initial π z))
    (step : ∀ l r, M.here P π z l = start r → I l r → ∀ hr : r.positive,
      ∀ w : List (Letter R B), w.length = (M.offer r hr).length →
        (M.here P π z (l ++ w)).positive →
        I (l ++ w) ((M.offer r hr).finish P π.sample r w))
    (l : List (Letter R B)) (r : State ι Q σ)
    (hl : M.here P π z l = start r) (hr : r.positive) : I l r := by
  suffices aux : ∀ (d : ℕ) u v a, M.here P π z u = start a → a.positive → I u a →
      v.length ≤ d → M.here P π z (u ++ v) = start r → I (u ++ v) r by
    exact aux l.length [] l (State.initial π z) rfl (State.initial_positive _ _)
      initial le_rfl hl
  intro d
  induction d with
  | zero =>
    intro u v a hu _ hi hv he
    have hv' : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hv', List.append_nil] at he ⊢
    exact start_inj (hu.symm.trans he) ▸ hi
  | succ d ih =>
    intro u v a hu ha hi hv he
    by_cases h0 : v = []
    · rw [h0, List.append_nil] at he ⊢
      exact start_inj (hu.symm.trans he) ▸ hi
    have hh : (M.here P π z (u ++ v)).positive := by rw [he]; exact hr
    let k := (M.offer a ha).length
    have hk : 0 < k := Nat.succ_pos _
    have hb : k ≤ v.length := by
      by_contra! h
      obtain ⟨q,hq⟩ := (M.inspect_ready P π z u a hu ha v hh h.le).2.1
        (List.length_pos_iff.mpr h0) h
      rw [he] at hq
      cases hq
    have hw : (v.take k).length = k := by simp [hb]
    have hp := M.supported_take P π z u v hh k
    have hx := (M.inspect_ready P π z u a hu ha (v.take k) hp hw.le).2.2 hw
    have hd : (v.drop k).length ≤ d := by rw [List.length_drop]; omega
    have hn := step u a hu hi ha (v.take k) hw hp
    rw [hx] at hp
    have hy := ih _ _ _ hx hp hn hd (by rwa [List.append_assoc, List.take_append_drop])
    rwa [List.append_assoc, List.take_append_drop] at hy

end
end SFM.InformationCost.Macro
