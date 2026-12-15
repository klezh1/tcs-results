module

public import SFM.InformationCostSweep

/-!
# Paying the posted charge of an epoch start

Only the posting boundary needs to check that its epoch label has not
previously been used. The inequality permits an epoch to begin without
being charged, and permits a final start exactly at the horizon. No
future assumption about the length of that epoch is made.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Prior Resample Movement Ticks Information
open scoped Classical
noncomputable section

namespace EpochClock
variable {Ω K ε : Type*} [Fintype Ω] {H : History Ω K} (C : EpochClock H ε) (T : ℕ)

def post (e : ε) (t : ℕ) (a : Ω) : ℝ :=
  if C.begun T e a ∧ (C.entry T e).time a = t then 1 else 0

theorem nonnegative (e : ε) (t : ℕ) (a : Ω) : 0 ≤ C.post T e t a := by
  unfold post
  split <;> norm_num

theorem once (e : ε) (a : Ω) :
    (∑ i : Fin T, C.post T e i.val a) ≤ flag (C.begun T e) a := by
  rw [Fin.sum_univ_eq_sum_range (fun j => C.post T e j a)]
  by_cases h : C.begun T e a
  · simp only [post, h, true_and, flag, ite_true, sum_ite_eq]
    split <;> norm_num
  · simp [post,flag,h]

theorem budget [Fintype ε] (price : Fin T → Ω → ℝ)
    (h : ∀ a, 0 < H.μ.p a → ∀ i, 0 < price i a → price i a ≤ 1 ∧
      ∃ e, C.begun T e a ∧ (C.entry T e).time a = i.val) :
    avg H.μ (fun a => ∑ i, price i a) ≤ ∑ e, prob H.μ.p (C.begun T e) := by
  have hh : (∑ e, prob H.μ.p (C.begun T e)) =
      avg H.μ (fun a => ∑ e, flag (C.begun T e) a) := by rw [avg_sum]; rfl
  rw [hh]
  apply avg_mono
  intro a ha
  refine le_trans (b := ∑ i : Fin T, ∑ e, C.post T e i a) (sum_le_sum ?_) ?_
  · intro i _
    rcases le_or_gt (price i a) 0 with hp | hp
    · exact hp.trans (sum_nonneg (fun e _ => C.nonnegative T e i a))
    obtain ⟨hp',e,he⟩ := h a ha i hp
    have hu := single_le_sum (s := univ) (fun j _ => C.nonnegative T j i a) (mem_univ e)
    exact hp'.trans ((show (1:ℝ) = C.post T e i a by rw [post,ite_eq_left he]).trans_le hu)
  · rw [sum_comm]
    exact sum_le_sum fun e _ => C.once T e a

end EpochClock

namespace Source
variable {Ω Code Q A R Y ι B σ τ ε : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] [Fintype R]
    (D : Source ι Q σ ε) (P : Kernels.Problem Ω Code Q A R Y S)
    (M : Macro ι Q R Y B σ τ S) (π : Kernels.Law Ω ι) (z : σ) (T : ℕ)
    (enabled close : State ι Q σ → Prop)

abbrev clock := M.clock P π z T (D.ticket enabled) close

theorem owner_at {j : ℕ} {a : Point ι R B T} {e : ε}
    (h : (D.clock P M π z T enabled close).slot j a = some e) :
    (D.log P M π z).epoch a j = e := by
  change M.readAt P π z T none (D.ticket enabled) j a = some e at h
  change D.tag (M.node P π z T j a) = e
  unfold Macro.readAt at h
  dsimp only at h
  unfold tag
  cases hd : (M.node P π z T j a).data with
  | ready d =>
    rw [hd] at h
    simp only [ticket] at h
    split at h
    · exact Option.some.inj h
    · cases h
  | busy _ => rw [hd] at h; cases h

theorem starts [Fintype ε] (price : State ι Q σ → ℝ)
    (hs : D.stores P π.sample M z) {I : ℕ → State ι Q σ → Prop}
    (initial : I 0 (State.initial π z)) (h : M.maintains P π.sample False I T)
    (hb : ∀ t < T, ∀ r, r.positive → I t r → 0 < price r →
      price r ≤ 1 ∧ enabled r ∧ ∀ j < t, (D.now r).owner j ≠ D.owner r) :
    avg (M.history P π z T).μ (M.total P π z T price) ≤
      ∑ e, prob (M.history P π z T).μ.p ((D.clock P M π z T enabled close).begun T e) := by
  let K := D.clock P M π z T enabled close
  refine K.budget T (fun i a => Macro.charge price (M.node P π z T i a)) ?_
  intro a ha i hq
  obtain ⟨r,he,hq'⟩ := Macro.boundary price hq
  have v : Macro.Ready P M π z T (launch (M.history P π z T) i) a r :=
    ⟨ha,i.isLt.le,he⟩
  obtain ⟨h₁,h₂,h₃⟩ := hb i i.isLt r v.positive (v.invariant initial h) hq'
  have hu : K.slot i a = some (D.owner r) := by
    change M.readAt P π z T none (D.ticket enabled) i a = _
    rw [Macro.readAt,he]
    exact ite_eq_left h₂
  refine ⟨by rw [he]; exact h₁, D.owner r,
    (K.begun_iff T _ a).mpr ⟨i,i.isLt.le,hu⟩, K.start_at T _ hu i.isLt.le ?_⟩
  intro j hj he'
  exact h₃ j hj ((v.owner D hs j hj.le).trans (D.owner_at P M π z T enabled close he'))

end Source
end
end SFM.InformationCost
