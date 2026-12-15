module

public import SFM.PriorBatchTail
public import SFM.InformationCostPaid

/-!
# Passing the guards of a complete plan

A check may be placed anywhere in the batch, including immediately
after its fresh observations. This permits the probability estimate
for the entire batch to be established on its launch distribution.
-/

@[expose] public section

namespace SFM.Prior.Machine
open Kernels
variable {Q R Y ι B σ : Type} {S : List Q → Type} [Fintype B]

theorem passes_append (M : Machine ι Q R Y B σ S) (z : σ) (h : List Q)
    (l w : List (Letter R B)) :
    M.passes z h (l ++ w) ↔ M.passes z h l ∧
      M.passes (M.finish z h l).1 (M.finish z h l).2 w := by
  induction l generalizing z h with
  | nil => simp [passes,finish]
  | cons e l ih =>
    rw [List.cons_append,passes,passes,finish,ih,and_assoc]

end SFM.Prior.Machine

namespace SFM.InformationCost.Macro
open Finset Prior Movement Budget
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] {T t : ℕ}
    (P : Kernels.Problem Ω Code Q A R Y S) (M : Macro ι Q R Y B σ τ S)
    (π : Kernels.Law Ω ι) (z : σ)

theorem clean_append (l : List (Letter R B)) (r : State ι Q σ)
    (hl : M.here P π z l = start r) (hr : r.positive)
    (w : List (Letter R B)) (hw : (M.here P π z (l ++ w)).positive)
    (hk : w.length = (M.offer r hr).length) (i : ι)
    (hi : 0 < (M.here P π z (l ++ w)).weight i) :
    0 < ((M.offer r hr).last P π.sample r w).weight i ∧
    ((M.rule P π.sample).clean P π (.ready z) (l ++ w) ↔
      (M.rule P π.sample).clean P π (.ready z) l ∧ (M.offer r hr).passes r w) := by
  let p := M.offer r hr
  let F := M.rule P π.sample
  let H := F.machine P π.sample
  have hi' := M.row_mono P π z l w i hi
  rw [hl] at hi'
  have hm := (M.inspect_ready P π z l r hl hr w hw hk.le).1
  rw [hm] at hi
  have hj : 0 < p.pilot.likelihood P π.sample p.localState r.paid i w :=
    pos_of_mul_pos_right hi (hr.1 _)
  have he := M.emulate P π.sample (start r) hr i hi' w hk
  have hd := (he.2 (he.1.symm ▸ hj)).2.1
  refine ⟨hi, ?_⟩
  let u := State.initial (Q := Q) π (Mode.ready (ι := ι) (R := R) (Y := Y) (B := B)
      (τ := τ) (S := S) z)
  have hv : (H.finish u [] l).1 = start r := hl
  have hh : (H.finish u [] l).2 = r.paid := by
    have h := (F.finish_state P π.sample u l).1
    change (H.finish u [] l).1.paid = (H.finish u [] l).2 at h
    rw [hv] at h
    exact h.symm
  change H.passes u [] (l ++ w) ↔ H.passes u [] l ∧ p.passes r w
  rw [Prior.Machine.passes_append, hv, hh]
  exact and_congr_right fun _ => hd

variable [Fintype R]

theorem survived (I : ℕ → State ι Q σ → Prop) (initial : I 0 (State.initial π z))
    (h : M.maintains P π.sample False I T) (a : Point ι R B T)
    (ha : 0 < (M.history P π z T).μ.p a)
    (safe : ∀ t, t < T → ∀ r : State ι Q σ, M.node P π z T t a = start r →
      I t r → ∀ hr : r.positive, (M.rule P π.sample).clean P π (.ready z)
        ((List.ofFn a.2).take t) →
      let p := M.offer r hr
      let w := ((List.ofFn a.2).drop t).take p.length
      0 < (p.last P π.sample r w).weight a.1 → p.passes r w) :
    ¬ (M.rule P π.sample).rejected P π (.ready z) a := by
  let F := M.rule P π.sample
  let W := List.ofFn a.2
  have hW : W.length = T := List.length_ofFn
  have hw := F.terminal_positive P π (.ready z) a ha
  obtain ⟨r,hr,_⟩ := M.terminal P False I π z initial h W hW hw (fun e => e.elim)
  have hpos : r.positive := by rw [hr] at hw; exact hw
  let J (l : List (Letter R B)) (_ : State ι Q σ) :=
    ∀ v, W = l ++ v → F.clean P π (.ready z) l
  apply not_not.mpr
  refine M.boundaries P π z J (fun _ _ => trivial) ?_ W r hr hpos [] (List.append_nil _).symm
  intro l u hl ih hu w hw' hp v hv
  have h0 : l.length + w.length + v.length = T := by
    rw [← List.length_append, ← List.length_append, ← hv, hW]
  have hn : 0 < w.length := hw' ▸ Nat.succ_pos _
  have ht : l.length < T := by omega
  have htake : W.take l.length = l := by rw [hv, List.append_assoc, List.take_left]
  have hw'' : (W.drop l.length).take (M.offer u hu).length = w := by
    rw [hv, List.append_assoc, List.drop_left, ← hw', List.take_left]
  have hL : (M.here P π z l).positive := by rw [hl]; exact hu
  have hi : certified P π.sample False I T l.length (M.here P π z l) :=
    M.invariant P False I π z initial h l ht.le hL (fun e => e.elim)
  rw [hl] at hi
  have hx : 0 < (M.here P π z (l ++ w)).weight a.1 := by
    apply M.row_mono P π z _ v
    rw [← hv]
    exact (F.full_weight P π (.ready z) a).symm ▸ ha
  obtain ⟨hj,hc⟩ := M.clean_append P π z l u hl hu w hp hw' a.1 hx
  have hs := ih (w ++ v) (hv.trans (List.append_assoc _ _ _))
  have hg := safe l.length ht u (by
    change M.here P π z (W.take l.length) = _
    rw [htake,hl]) hi hu (by rw [show (List.ofFn a.2) = W from rfl,htake]; exact hs)
  change 0 < ((M.offer u hu).last P π.sample u
      ((W.drop l.length).take (M.offer u hu).length)).weight a.1 →
    (M.offer u hu).passes u ((W.drop l.length).take (M.offer u hu).length) at hg
  rw [hw''] at hg
  exact hc.mpr ⟨hs,hg hj⟩

end
end SFM.InformationCost.Macro
