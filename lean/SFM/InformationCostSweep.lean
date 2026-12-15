module

public import SFM.InformationCostVisit

/-!
# Replay of the conditional graph sweep

The current ordinary and retained mismatch tables are evaluated locally
from the row weights. At each supported sweep their entries coincide
with the history conditioned at birth. Consequently the public graph
update agrees exactly with the canonical one in the counting argument.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Prior Resample Movement Ticks Information RelativeGain FilterEpoch FilterSweep
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ ε L : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] [Fintype R]
    {P : Kernels.Problem Ω Code Q A R Y S} {M : Macro ι Q R Y B σ τ S}
    {π : Kernels.Law Ω ι} {z : σ} {T : ℕ}
    {a x : Point ι R B T} {r r₀ : State ι Q σ}
    {birth : Stop (M.history P π z T)}

theorem Macro.Ready.invariant {u : Stop (M.history P π z T)} (v : Ready P M π z T u a r)
    {I : ℕ → State ι Q σ → Prop}
    (initial : I 0 (State.initial π z)) (h : M.maintains P π.sample False I T) :
    I (u.time a) r := by
  let l := (List.ofFn a.2).take (u.time a)
  have ht : l.length = u.time a := by simp [l, v.time]
  have hi := M.invariant P False I π z initial h l (ht.le.trans v.time)
    ((M.rule P π.sample).read_positive P π (.ready z) a v.time v.support) (fun h => h.elim)
  change Macro.certified P π.sample False I T l.length (M.node P π z T (u.time a) a) at hi
  rw [v.state, ht] at hi
  exact hi

private theorem graph_ext [Fintype L] {n : ℕ} (K : Store L n)
    {d h d' h' : L → L → ℝ} (hd : d = d') (hg : h = h')
    (h₁ : ∀ i, ¬ h i i < d i i / 2) (h₂ : ∀ i j, h i j = h j i)
    (h₃ : ∀ i, ¬ h' i i < d' i i / 2) (h₄ : ∀ i j, h' i j = h' j i) :
    (plan K d h h₁ h₂).next = (plan K d' h' h₃ h₄).next := by
  subst d' h'
  rfl

namespace Source
variable (D : Source ι Q σ ε) (hs : D.stores P π.sample M z)
    (X : L → ι → Bool) (n : ℕ)
    (b : Macro.Ready P M π z T birth a r₀)
    (e : ε) (sweeping : State ι Q σ → Prop)
include hs

/-- The floor and drift hypotheses involve only two ordinary laws on
the finite prior, one from stored weights and one current. -/
theorem legal_timeline
    {I : ℕ → State ι Q σ → Prop}
    (initial : I 0 (State.initial π z)) (h : M.maintains P π.sample False I T)
    (hf : ∀ q, 0 < born (r₀.rows b.positive) X q →
      1 / (n : ℝ)^3 ≤ born (r₀.rows b.positive) X q)
    (hr : ∀ t < T, ∀ r : State ι Q σ, ∀ hv : r.positive, I t r → D.owner r = e →
      sweeping r → (D.now r).weight (birth.time a) = r₀.weight →
      ∀ q, 9 / 10 * born (r₀.rows b.positive) X q ≤ born (r.rows hv) X q) :
    Legal (D.timeline X n birth b.support e sweeping) T
      (fun w => (D.log P M π z).erase e w ≠ none) := by
  refine legal birth b.support _ n _ _ _ _ ?_ ?_
  · intro q
    rw [b.ordinary]
    exact hf q
  · intro t ht w hw htime haw q
    obtain ⟨v,hs',he,hz⟩ := D.wake X n birth b.support e sweeping ht hw ⟨htime,haw⟩
    have hh := hr t ht v hs'.positive (hs'.invariant initial h) he hz
      (hs'.birth_weight D hs b hw htime) q
    rw [b.ordinary]
    refine hh.trans_eq ?_
    rw [← hs'.ordinary]
    unfold born
    simp only [startLaw, Stop.row, launch]

theorem weight_at {t : ℕ} (ht : t < T)
    (hx : 0 < (startLaw birth b.support).p x) (he : birth.time a ≤ t)
    (v : Macro.Ready P M π z T (launch (M.history P π z T) (⟨t,ht⟩ : Fin T)) x r) :
    (D.timeline X n birth b.support e sweeping).weight t x =
      g X (r.rows v.positive) (fun i => ¬ (D.now r).lost e i) := by
  funext i j
  have h := v.joint D hs e X i j
  rw [Stop.row] at h
  rw [Timeline.weight, g, current_p _ hx, branch_kernel birth b.support hx he]
  exact h

variable [Fintype L]

theorem replay_sweep {t : ℕ} (ht : t < T)
    (hx : 0 < (startLaw birth b.support).p x)
    (hw : (D.timeline X n birth b.support e sweeping).awake t x)
    (v : Macro.Ready P M π z T (launch (M.history P π z T) (⟨t,ht⟩ : Fin T)) x r) :
    let U := D.timeline X n birth b.support e sweeping
    U.frame (t+1) x =
      (sweep X (r.rows v.positive) (fun i => ¬ (D.now r).lost e i)
        (r₀.rows b.positive) (U.frame t x)).next := by
  dsimp only
  rw [Timeline.frame_next, ite_eq_left hw]
  apply graph_ext
  · funext i j
    exact b.ordinary X (i,j)
  · exact D.weight_at hs X n b e sweeping ht hx hw.1 v

end Source
end
end SFM.InformationCost
