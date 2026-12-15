module

public import SFM.InformationCostPlan

/-!
# Induction over complete batches

The host supplies an invariant at public boundaries. During a batch, the
inductive claim instead certifies its continuation on every supported
completion, including the branch at the zero-remaining transition. The
time bound excludes partial batches at the final horizon.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Prior
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ α : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] {T : ℕ}
    (P : Kernels.Problem Ω Code Q A R Y S) (x : ι → Ω)

/-- A complete batch must fit and preserve the boundary claim.
Use guard true for correctness and guard false for accounting, where
even branches with a failed virtual check must be included. -/
def Plan.sound (p : Plan ι Q R Y B σ τ S) (guard : Prop)
    (I : ℕ → State ι Q σ → Prop) (T t : ℕ) (s : State ι Q α) : Prop :=
  t + p.length ≤ T ∧ ∀ l, l.length = p.length → (guard → p.passes s l) →
    (p.finish P x s l).positive → I (t + l.length) (p.finish P x s l)

namespace Macro
variable (M : Macro ι Q R Y B σ τ S)
    (guard : Prop) (I : ℕ → State ι Q σ → Prop)

def certified (T t : ℕ) (s : State ι Q (Mode ι Q R Y B σ τ S)) : Prop :=
  match s.data with
  | .ready d => I t (repack s d)
  | .busy p => p.sound P x guard I T t s

def maintains (T : ℕ) : Prop :=
  ∀ t, t < T → ∀ s, I t s → ∀ hs : s.positive,
    (M.offer s hs).sound P x guard I T t s

theorem current_sound (h : M.maintains P x guard I T) {t : ℕ} (ht : t < T)
    (s : State ι Q (Mode ι Q R Y B σ τ S)) (hs : s.positive)
    (hi : certified P x guard I T t s) :
    (M.current s hs).sound P x guard I T t s := by
  rcases s with ⟨d,b,w⟩
  cases d with
  | ready a => exact h t ht ⟨a,b,w⟩ hi hs
  | busy p => exact hi

theorem advance_sound {t : ℕ}
    (s : State ι Q (Mode ι Q R Y B σ τ S)) (hs : s.positive)
    (hh : (M.current s hs).sound P x guard I T t s) (e : Letter R B)
    (hk : guard → ((M.rule P x).step s).action.keep e)
    (hp : (((M.rule P x).step s).advance P x e).positive) :
    certified P x guard I T (t+1) (((M.rule P x).step s).advance P x e) := by
  let p := M.current s hs
  have bound : t + p.length ≤ T := hh.1
  have keep : guard → (p.first s).keep e := by
    rw [M.step P x s hs] at hk
    exact hk
  rw [M.commit P x s hs] at hp ⊢
  change certified P x guard I T (t+1) (repack (p.after P x s e) (p.next P x s e))
  by_cases hc : p.remaining = 0
  · rw [Plan.next, ite_eq_left hc]
    have he := hh.2 [e] (by change 1 = p.remaining + 1; rw [hc])
      (fun hg => ⟨keep hg, trivial⟩) (by rw [Plan.finish_one]; exact hp)
    rw [Plan.finish_one] at he
    exact he
  · rw [Plan.next, ite_eq_right hc]
    change (p.tail e).sound P x guard I T (t+1) (p.after P x s e)
    have he : p.length = (p.tail e).length + 1 := by
      simp only [Plan.length, Plan.tail]
      omega
    refine ⟨by omega, ?_⟩
    intro l hl hk' hp'
    have hn := hh.2 (e :: l) (by rw [List.length_cons, hl]; exact he.symm)
      (fun hg => (p.passes_cons P x s e l).mpr ⟨keep hg, hk' hg⟩)
      (by rw [Plan.finish_cons]; exact hp')
    rw [Plan.finish_cons, List.length_cons, show t + (l.length + 1) = t + 1 + l.length by omega]
      at hn
    exact hn

theorem advance (h : M.maintains P x guard I T) {t : ℕ} (ht : t < T)
    (s : State ι Q (Mode ι Q R Y B σ τ S)) (hs : s.positive)
    (hi : certified P x guard I T t s) (e : Letter R B)
    (hk : guard → ((M.rule P x).step s).action.keep e)
    (hp : (((M.rule P x).step s).advance P x e).positive) :
    certified P x guard I T (t+1) (((M.rule P x).step s).advance P x e) :=
  M.advance_sound P x guard I s hs (M.current_sound P x guard I h ht s hs hi) e hk hp

variable (π : Kernels.Law Ω ι) (z : σ)

/-- No single-step proof need be provided by the host. -/
theorem invariant (initial : I 0 (State.initial π z))
    (h : M.maintains P π.sample guard I T) (l : List (Letter R B)) (ht : l.length ≤ T)
    (hp : ((M.rule P π.sample).read P π (.ready z) l).positive)
    (hl : guard →
      ((M.rule P π.sample).machine P π.sample).passes (State.initial π (.ready z)) [] l) :
    certified P π.sample guard I T l.length ((M.rule P π.sample).read P π (.ready z) l) := by
  let F := M.rule P π.sample
  induction l using List.reverseRecOn with
  | nil => exact initial
  | append_singleton l e ih =>
    rw [List.length_append, List.length_singleton] at ht ⊢
    rw [Rule.read_snoc] at hp ⊢
    have hw (i : ι) : 0 ≤ (F.read P π (.ready z) l).weight i := by
      rw [Rule.read_weight]
      exact Machine.weights_nonneg _ _ _ _ _ _
    have hs := ((F.step _).parent P π e hw hp).1
    have hh (hg : guard) := (F.passes_snoc P π (.ready z) l e).mp (hl hg)
    exact M.advance P π.sample guard I h ht _ hs
      (ih (by omega) hs (fun hg => (hh hg).1)) e (fun hg => (hh hg).2) hp

theorem terminal (initial : I 0 (State.initial π z))
    (h : M.maintains P π.sample guard I T) (l : List (Letter R B)) (ht : l.length = T)
    (hp : ((M.rule P π.sample).read P π (.ready z) l).positive)
    (hl : guard →
      ((M.rule P π.sample).machine P π.sample).passes (State.initial π (.ready z)) [] l) :
    ∃ s, ((M.rule P π.sample).read P π (.ready z) l) = start s ∧ I T s := by
  have hi := M.invariant P guard I π z initial h l ht.le hp hl
  rw [ht] at hi
  generalize ((M.rule P π.sample).read P π (.ready z) l) = s at hi ⊢
  rcases s with ⟨d,b,w⟩
  cases d with
  | ready a => exact ⟨⟨a,b,w⟩,rfl,hi⟩
  | busy p =>
    have hj : T + (p.remaining + 1) ≤ T := hi.1
    omega

end Macro
end
end SFM.InformationCost
