module

public import SFM.InformationCostRetention
public import SFM.InformationCostEpochSource

/-!
# Erasure accounting at the beginning and end of the run

An unused epoch tag need never be distinguished from a default value.
The controller specifies which public boundaries belong to an epoch.
A rejection is allowed only at such a boundary. At the final state,
the observed log gives the exact list of charged epochs on each row.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Prior Budget Movement Information RelativeGain Resample
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ ε : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] [Fintype R]
    (P : Kernels.Problem Ω Code Q A R Y S) (M : Macro ι Q R Y B σ τ S)
    (π : Kernels.Law Ω ι) (z : σ) (T : ℕ)

namespace Macro

def endpoint : Stop (M.history P π z T) :=
  ⟨fun _ => T, fun _ _ _ _ _ => rfl⟩

theorem ends {I : ℕ → State ι Q σ → Prop}
    (initial : I 0 (State.initial π z)) (h : M.maintains P π.sample False I T)
    (a : Point ι R B T) (ha : 0 < (M.history P π z T).μ.p a) :
    ∃ r, Ready P M π z T (M.endpoint P π z T) a r ∧ I T r := by
  have hp := (M.rule P π.sample).terminal_positive P π (.ready z) a ha
  obtain ⟨r,he,hi⟩ := M.terminal P False I π z initial h (List.ofFn a.2)
    List.length_ofFn hp (fun h => h.elim)
  refine ⟨r, ⟨ha,le_rfl,?_⟩, hi⟩
  change M.here P π z ((List.ofFn a.2).take T) = _
  rw [List.take_of_length_le (by simp)]
  exact he

end Macro

namespace Source
variable (D : Source ι Q σ ε)

def ticket (enabled : State ι Q σ → Prop) (r : State ι Q σ) : Option ε :=
  if enabled r then some (D.owner r) else none

theorem started (enabled close : State ι Q σ → Prop)
    (he : ∀ r i, D.reject r i → enabled r) (e : ε) (a : Point ι R B T)
    (ha : (D.log P M π z).erase e a ≠ none) :
    (M.clock P π z T (D.ticket enabled) close).begun T e a := by
  obtain ⟨t,ht,ho,hr⟩ := ((D.log P M π z).occurs _ a).mp ha
  apply ((M.clock P π z T (D.ticket enabled) close).begun_iff T e a).mpr
  refine ⟨t,ht,?_⟩
  change D.tag (M.node P π z T t a) = e at ho
  change D.marked (M.node P π z T t a) a.1 at hr
  change M.readAt P π z T none (D.ticket enabled) t a = some e
  unfold tag at ho
  unfold marked at hr
  unfold Macro.readAt
  dsimp only
  cases hd : (M.node P π z T t a).data with
  | ready d =>
    rw [hd] at ho hr
    exact (ite_eq_left (he _ _ hr)).trans (congrArg some ho)
  | busy p =>
    rw [hd] at hr
    exact False.elim hr

def finalLoss (u : State ι Q (Mode ι Q R Y B σ τ S)) (e : ε) (i : ι) : Prop :=
  match u.data with
  | .ready d => (D.now (repack u d)).lost e i
  | .busy _ => False

theorem terminal_loss (hs : D.stores P π.sample M z) {I : ℕ → State ι Q σ → Prop}
    (initial : I 0 (State.initial π z)) (h : M.maintains P π.sample False I T)
    (a : Point ι R B T) (ha : 0 < (M.history P π z T).μ.p a) (e : ε) :
    (D.log P M π z).erase e a ≠ none ↔
      D.finalLoss (M.node P π z T T a) e a.1 := by
  obtain ⟨r,v,_⟩ := M.ends P π z T initial h a ha
  have he : M.node P π z T T a = Macro.start r := v.state
  rw [he]
  exact v.loss_final D hs e rfl

theorem terminal_mass [Fintype ε] (hs : D.stores P π.sample M z)
    {I : ℕ → State ι Q σ → Prop} (initial : I 0 (State.initial π z))
    (h : M.maintains P π.sample False I T) :
    Journal.erasureMass (M.history P π z T) (D.log P M π z).erase =
      avg (M.history P π z T).μ
        (fun a => ∑ e, flag (D.finalLoss (M.node P π z T T a) e) a.1) := by
  rw [expected_erasures]
  unfold avg
  refine sum_congr rfl fun a _ => ?_
  rcases ((M.history P π z T).μ.nonneg a).eq_or_lt with ha | ha
  · rw [← ha,zero_mul,zero_mul]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  simp only [flag, D.terminal_loss P M π z T hs initial h a ha e]

end Source
end
end SFM.InformationCost
