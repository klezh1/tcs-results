module

public import SFM.InternalPriceWindows

/-!
# Routing the activated local orders at their actual prefixes

A change inside a window preserves the *set* before all later windows.
Thus the same four-corner locations work for every choice of the other
activations. Unchanged intervals can be included as empty local paths.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Slab SlabSlack Interleave
open scoped Classical
noncomputable section

variable {α ι K W : Type*} [DecidableEq α] {A : ι → Finset α} {S : K → Site α}
  {P : Finset α} {l m : List K} {u v w : List ι}

namespace Route

theorem trans (h : Route A S u v l) (g : Route A S v w m) :
    Route A S u w (l ++ m) := by
  induction h with
  | stop => exact g
  | step hp ha hb _ ih => exact .step hp ha hb (ih g)

theorem perm (h : Route A S u v l) : u.Perm v := by
  induction h with
  | stop => exact .refl _
  | step _ _ _ _ ih =>
    exact (List.Perm.append_left _ (List.Perm.swap _ _ _)).trans ih

theorem cover_eq (h : Route A S u v l) : cover A u = cover A v := by
  induction h with
  | stop => rfl
  | step _ _ _ _ ih => rw [← ih]; simp only [cover_append, cover, union_left_comm]

end Route

/-- A local path can be executed with any earlier ordering of the
specified predecessor set and with any later suffix. -/
def AtPrefix (A : ι → Finset α) (S : K → Site α) (P : Finset α)
    (u v : List ι) (l : List K) : Prop :=
  ∀ pre post, cover A pre = P →
    Route A S (pre ++ u ++ post) (pre ++ v ++ post) l

namespace AtPrefix

theorem stop : AtPrefix A S P u u [] :=
  fun _ _ _ => .stop _

theorem swap {k : K} {i j : ι}
    (hp : (S k).P = P ∪ cover A u) (ha : (S k).A = A i) (hb : (S k).B = A j) :
    AtPrefix A S P (u ++ i :: j :: v) (u ++ j :: i :: v) [k] := by
  intro pre post he
  have hP : (S k).P = cover A (pre ++ u) := by rw [cover_append, he, hp]
  simpa only [List.append_assoc, List.cons_append] using
    (Route.step (v := v ++ post) hP ha hb (.stop _))

theorem trans (h : AtPrefix A S P u v l) (g : AtPrefix A S P v w m) :
    AtPrefix A S P u w (l ++ m) :=
  fun pre post hp => (h pre post hp).trans (g pre post hp)

theorem append {u' v' : List ι}
    (h : AtPrefix A S P u v l) (g : AtPrefix A S (P ∪ cover A u) u' v' m) :
    AtPrefix A S P (u ++ u') (v ++ v') (l ++ m) := by
  intro pre post hp
  have he : cover A (pre ++ v) = P ∪ cover A u := by
    have hc := (h pre [] hp).cover_eq
    simp only [List.append_nil] at hc
    rw [← hc, cover_append, hp]
  have h₁ := h pre (u' ++ post) hp
  have h₂ := g (pre ++ v) post he
  simp only [List.append_assoc] at h₁ h₂ ⊢
  exact h₁.trans h₂

end AtPrefix

variable (old new : W → List ι) (path : W → List K)

/-- Window boundaries refer throughout to the original concatenation. -/
inductive Tiles (A : ι → Finset α) (S : K → Site α) : Finset α → List W → Prop
  | done (P : Finset α) : Tiles A S P []
  | add {P : Finset α} {x : W} {xs : List W}
      (h : AtPrefix A S P (old x) (new x) (path x))
      (tail : Tiles A S (P ∪ cover A (old x)) xs) : Tiles A S P (x :: xs)

def applied (ls : List W) (a : W → Bool) : List ι :=
  ls.flatMap fun x => if a x then new x else old x

variable {old new path} {ls : List W}

theorem Tiles.local_route (h : Tiles old new path A S P ls) (a : W → Bool) :
    AtPrefix A S P (ls.flatMap old) (applied old new ls a) (active ls path a) := by
  induction h with
  | done => exact AtPrefix.stop
  | @add P x xs h _ ih =>
    change AtPrefix A S P (old x ++ xs.flatMap old)
      ((if a x then new x else old x) ++ applied old new xs a)
      ((if a x then path x else []) ++ active xs path a)
    cases a x with
    | false => exact AtPrefix.stop.append ih
    | true => exact h.append ih

theorem Tiles.route (h : Tiles old new path A S ∅ ls) (a : W → Bool) :
    Route A S (ls.flatMap old) (applied old new ls a) (active ls path a) := by
  simpa only [List.nil_append, List.append_nil] using h.local_route a [] [] rfl

end
end SFM.InternalPrice
