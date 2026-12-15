module

public import SFM.InformationCostErasures
public import SFM.InformationCostBoundaries

/-!
# Public storage for prospective gains

The controller can retain the finite prefix of past row weights and
exclusions. The extension after a batch replays only the local pilot on
prefixes of the observed word. No circular evaluation of the host at
the very node where it must choose that pilot is required.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Prior Budget
open scoped Classical
noncomputable section

/-- Only entries with index strictly below time are used. -/
structure Memory (ι ε : Type) where
  time : ℕ
  weight : ℕ → ι → ℝ
  owner : ℕ → ε
  reject : ℕ → ι → Prop

/-- The host provides the previous memory and the current epoch decision.
A busy tick makes no new exclusion. -/
structure Source (ι Q σ ε : Type) where
  past : σ → Memory ι ε
  owner : State ι Q σ → ε
  reject : State ι Q σ → ι → Prop
  blank : ε

variable {Ω Code Q A R Y ι B σ τ ε L : Type} {S : List Q → Type}

namespace Memory
variable (d : Memory ι ε)

def empty (e : ε) : Memory ι ε :=
  ⟨0, fun _ _ => 0, fun _ => e, fun _ _ => False⟩

def fresh (t : ℕ) (i : ι) : Prop :=
  d.reject t i ∧ ∀ j, j < t → d.owner j = d.owner t → ¬ d.reject j i

def put (w : ι → ℝ) (e : ε) (u : ι → Prop) : Memory ι ε where
  time := d.time
  weight j := if j < d.time then d.weight j else w
  owner j := if j < d.time then d.owner j else e
  reject j := if j < d.time then d.reject j else u

theorem weight_put (w : ι → ℝ) (e : ε) (u : ι → Prop) :
    (d.put w e u).weight d.time = w := by simp [put]

variable [Fintype B] (P : Kernels.Problem Ω Code Q A R Y S) (x : ι → Ω)

def extend (blank e : ε) (u : ι → Prop) (s : State ι Q σ)
    (p : Plan ι Q R Y B σ τ S) (l : List (Letter R B)) : Memory ι ε where
  time := d.time + l.length
  weight j := if j < d.time then d.weight j
    else (p.last P x s (l.take (j - d.time))).weight
  owner j := if j < d.time then d.owner j else if j = d.time then e else blank
  reject j := if j < d.time then d.reject j else if j = d.time then u else fun _ => False

end Memory

namespace Source
variable (D : Source ι Q σ ε)

/-- The inclusive record at a boundary is formed before the next
pilot is selected. -/
def now (s : State ι Q σ) :=
  (D.past s.data).put s.weight (D.owner s) (D.reject s)

theorem now_weight (s : State ι Q σ) :
    (D.now s).weight (D.now s).time = s.weight :=
  Memory.weight_put _ _ _ _

def words [Fintype L] [Fintype ι] (X : L → ι → Bool) (s : Scale) (n T : ℕ)
    (r : State ι Q σ) :=
  rowRecords X (D.now r).weight (D.now r).fresh s n T (D.now r).time

variable [Fintype B] (P : Kernels.Problem Ω Code Q A R Y S) (x : ι → Ω)

/-- An arbitrary host can install this continuation by providing a
public write operation. The length, actions and gain are unchanged. -/
def attach (write : σ → Memory ι ε → σ) (s : State ι Q σ)
    (p : Plan ι Q R Y B σ τ S) : Plan ι Q R Y B σ τ S where
  remaining := p.remaining
  pilot := p.pilot
  localState := p.localState
  close l u := write (p.close l u) ((D.past s.data).extend P x D.blank (D.owner s)
    (D.reject s) s p l)

theorem attach_log (write : σ → Memory ι ε → σ)
    (hw : ∀ d m, D.past (write d m) = m) (s : State ι Q σ)
    (p : Plan ι Q R Y B σ τ S) (l : List (Letter R B)) :
    D.past (((D.attach P x write s p).finish P x s l).data) =
      (D.past s.data).extend P x D.blank (D.owner s) (D.reject s) s
        (D.attach P x write s p) l :=
  hw _ _

theorem attach_finish (write : σ → Memory ι ε → σ) (s : State ι Q σ)
    (p : Plan ι Q R Y B σ τ S) (l : List (Letter R B)) :
    (D.attach P x write s p).finish P x s l =
      repack (p.finish P x s l) (write (p.finish P x s l).data
        ((D.past s.data).extend P x D.blank (D.owner s) (D.reject s) s p l)) := rfl

theorem attach_gain [Fintype L] [Fintype R] [Fintype ι]
    (write : σ → Memory ι ε → σ) (s : State ι Q σ) (p : Plan ι Q R Y B σ τ S)
    (hs : s.positive) (X : L → ι → Bool) (a : Scale) (n T : ℕ) (b : ℝ) :
    (D.attach P x write s p).gain P x s.paid (s.rows hs) X (D.words X a n T s) b a.n =
      p.gain P x s.paid (s.rows hs) X (D.words X a n T s) b a.n := rfl

variable [Fintype ι] (M : Macro ι Q R Y B σ τ S)

def stores (z : σ) : Prop :=
  (D.past z).time = 0 ∧ ∀ r, ∀ hr : r.positive,
    ∀ l : List (Letter R B), l.length = (M.offer r hr).length →
      D.past (((M.offer r hr).finish P x r l).data) =
        (D.past r.data).extend P x D.blank (D.owner r) (D.reject r) r (M.offer r hr) l

def wrap (write : σ → Memory ι ε → σ) : Macro ι Q R Y B σ τ S where
  offer r hr := D.attach P x write r (M.offer r hr)
  result := M.result
  fallback := M.fallback

theorem wrap_stores (write : σ → Memory ι ε → σ)
    (hw : ∀ d m, D.past (write d m) = m) (z : σ) (hz : (D.past z).time = 0) :
    D.stores P x (D.wrap P x M write) z :=
  ⟨hz, fun s hs l _ => D.attach_log P x write hw s (M.offer s hs) l⟩

end Source
end
end SFM.InformationCost
