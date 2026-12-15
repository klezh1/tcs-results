module

public import SFM.InformationCostInvariant
public import SFM.InformationCostRule

/-!
# Public batch intervals from the machine state

There is no disjointness hypothesis. The number of committed letters
still owed decreases by at most one in a tick. This holds even on a
null path where the fallback action leaves auxiliary state unchanged.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Prior
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι]

def Mode.pending : Mode ι Q R Y B σ τ S → ℕ
  | .ready _ => 0
  | .busy p => p.length

namespace Macro
variable (P : Kernels.Problem Ω Code Q A R Y S) (x : ι → Ω)
    (M : Macro ι Q R Y B σ τ S)

/-- Tickets are issued only at public boundaries with positive mass. -/
def slot (s : State ι Q (Mode ι Q R Y B σ τ S)) : ℕ :=
  if hs : s.positive then
    match s.data with
    | .ready d => (M.offer (repack s d) hs).length
    | .busy _ => 0
  else 0

theorem slot_start (s : State ι Q σ) (hs : s.positive) :
    M.slot (start s) = (M.offer s hs).length := by
  have hp : (start s : State ι Q (Mode ι Q R Y B σ τ S)).positive := hs
  rw [slot, dite_eq_left hp]
  rfl

theorem slot_pos {s : State ι Q (Mode ι Q R Y B σ τ S)} (hp : 0 < M.slot s) :
    ∃ r : State ι Q σ, s = start r ∧ r.positive := by
  rw [slot] at hp
  split at hp
  · rename_i hs
    rcases s with ⟨d,b,w⟩
    cases d with
    | ready a => exact ⟨⟨a,b,w⟩,rfl,hs⟩
    | busy p => exact False.elim (lt_irrefl 0 hp)
  · contradiction

theorem committed (s : State ι Q (Mode ι Q R Y B σ τ S)) (hs : s.positive) :
    s.data.pending + M.slot s = (M.current s hs).length := by
  rw [slot, dite_eq_left hs]
  rcases s with ⟨d,b,w⟩
  cases d <;> simp [Mode.pending, current]

theorem pending_next (s : State ι Q (Mode ι Q R Y B σ τ S)) (hs : s.positive)
    (e : Letter R B) :
    (((M.rule P x).step s).advance P x e).data.pending = (M.current s hs).remaining := by
  rw [M.commit P x _ hs]
  let p := M.current s hs
  change (p.next P x s e).pending = p.remaining
  by_cases h : p.remaining = 0
  · simp [Plan.next, h, Mode.pending]
  · simp only [Plan.next, ite_eq_right h, Mode.pending, Plan.tail, Plan.length]
    omega

theorem tick (s : State ι Q (Mode ι Q R Y B σ τ S)) (e : Letter R B) :
    s.data.pending + M.slot s ≤
      (((M.rule P x).step s).advance P x e).data.pending + 1 := by
  by_cases hs : s.positive
  · rw [M.committed _ hs, M.pending_next P x _ hs]
    exact le_rfl
  · rw [slot, dite_eq_right hs, Rule.step, dite_eq_right hs]
    exact Nat.le_succ _

variable (π : Kernels.Law Ω ι) (z : σ) (T : ℕ)

def here (l : List (Letter R B)) :=
  (M.rule P π.sample).read P π (.ready z) l

def node (t : ℕ) (a : Point ι R B T) := M.here P π z ((List.ofFn a.2).take t)

theorem node_tick (t : ℕ) (ht : t < T) (a : Point ι R B T) :
    (M.node P π z T t a).data.pending + M.slot (M.node P π z T t a) ≤
      (M.node P π z T (t+1) a).data.pending + 1 := by
  have hl : t < (List.ofFn a.2).length := by simpa using ht
  unfold node here
  rw [List.take_add_one, List.getElem?_eq_getElem hl, Option.toList_some, Rule.read_snoc]
  exact M.tick P π.sample _ _

theorem separated {i j : Fin T} (hij : i < j) (a : Point ι R B T)
    (hj : 0 < M.slot (M.node P π z T j a)) :
    i.val + M.slot (M.node P π z T i a) ≤ j.val := by
  let D (t : ℕ) := (M.node P π z T t a).data.pending
  have hs (t : ℕ) (ht : t < T) : t + D t ≤ (t+1) + D (t+1) := by
    have h := M.node_tick P π z T t ht a
    change D t + _ ≤ D (t+1) + 1 at h
    omega
  have hm (t : ℕ) (h : i.val+1 ≤ t) (hb : t ≤ T) :
      (i.val + 1) + D (i.val + 1) ≤ t + D t := by
    induction t, h using Nat.le_induction with
    | base => exact le_rfl
    | succ t _ ih => exact (ih (by omega)).trans (hs t hb)
  have hu := hm j.val hij j.isLt.le
  obtain ⟨r,he,_⟩ := M.slot_pos hj
  have hz : D j.val = 0 := by unfold D; rw [he]; rfl
  have ht := M.node_tick P π z T i i.isLt a
  change D i.val + _ ≤ D (i.val+1) + 1 at ht
  omega

variable [Fintype R]

/-- Impossible prefixes might request a batch past the end. Such a
request creates no interval. On supported prefixes the host invariant
will ensure that every ticket is honored in full. -/
def batches : Batches (ruleHistory P (M.rule P π.sample) π (.ready z) T) T where
  len i a :=
    let k := M.slot (M.node P π z T i a)
    if i.val + k ≤ T then k else 0
  publicLength i a b he := by
    have hh : M.node P π z T i a = M.node P π z T i b := congrArg (M.here P π z) he
    rw [hh]
  enough i a := by
    dsimp only
    split
    · assumption
    · exact i.isLt.le
  wait i j hij a hj := by
    dsimp only at hj ⊢
    split at hj
    · split
      · exact M.separated P π z T hij a hj
      · exact le_of_lt hij
    · contradiction

variable {T} (I : ℕ → State ι Q σ → Prop)

theorem fits (initial : I 0 (State.initial π z))
    (h : M.maintains P π.sample False I T) (i : Fin T) (a : Point ι R B T)
    (ha : 0 < (ruleHistory P (M.rule P π.sample) π (.ready z) T).μ.p a) :
    i.val + (M.current (M.node P π z T i a)
      ((M.rule P π.sample).read_positive P π (.ready z) a i.isLt.le ha)).length ≤ T := by
  have hp := (M.rule P π.sample).read_positive P π (.ready z) a i.isLt.le ha
  have ht : ((List.ofFn a.2).take i.val).length = i.val := by simp [i.isLt.le]
  have hi := M.invariant P False I π z initial h _ (ht.le.trans i.isLt.le) hp
    (fun h => h.elim)
  rw [ht] at hi
  exact (M.current_sound P π.sample False I h i.isLt _ hp hi).1

theorem length_eq (initial : I 0 (State.initial π z))
    (h : M.maintains P π.sample False I T) (i : Fin T) (a : Point ι R B T)
    (ha : 0 < (ruleHistory P (M.rule P π.sample) π (.ready z) T).μ.p a) :
    (M.batches P π z T).len i a = M.slot (M.node P π z T i a) := by
  have hf := M.fits P π z I initial h i a ha
  have hp : (M.node P π z T i a).positive :=
    (M.rule P π.sample).read_positive P π (.ready z) a i.isLt.le ha
  have he := M.committed _ hp
  simp only [batches]
  exact ite_eq_left (by omega)

end Macro
end
end SFM.InformationCost
