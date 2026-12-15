module

public import SFM.InformationCostRule

/-!
# One latent removal per epoch

The public state identifies the current epoch and a set of rejected
rows. Further rejection of a row in the same epoch has no effect. The
word at a launch can therefore use an ordinary prefix computation,
while the total charge counts exactly those epochs in which a rejection
occurred.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Prior Resample Movement Information Ticks
open scoped Classical
noncomputable section

structure EpochLog (ι R B ε : Type) where
  owner : ℕ → List (Letter R B) → ε
  reject : ℕ → List (Letter R B) → ι → Prop

namespace EpochLog
variable {Ω Code Q A R Y ι B σ ε : Type} {S : List Q → Type} {T : ℕ}
    (D : EpochLog ι R B ε)

def fresh (t : ℕ) (l : List (Letter R B)) (i : ι) : Prop :=
  D.reject t l i ∧ ∀ j, j < t → D.owner j (l.take j) = D.owner t l →
    ¬ D.reject j (l.take j) i

def epoch (a : Point ι R B T) (t : ℕ) :=
  D.owner t ((List.ofFn a.2).take t)

def rejects (a : Point ι R B T) (t : ℕ) :=
  D.reject t ((List.ofFn a.2).take t) a.1

def hit (e : ε) (a : Point ι R B T) (t : ℕ) : Prop :=
  t ≤ T ∧ D.epoch a t = e ∧ D.rejects a t

def erase (e : ε) (a : Point ι R B T) : Option ℕ :=
  if h : ∃ t, D.hit e a t then some (Nat.find h) else none

theorem occurs (e : ε) (a : Point ι R B T) :
    D.erase e a ≠ none ↔ ∃ t, D.hit e a t := by
  unfold erase
  split <;> simp_all

theorem first (e : ε) (a : Point ι R B T) (t : ℕ) :
    D.erase e a = some t ↔ D.hit e a t ∧ ∀ j < t, ¬ D.hit e a j := by
  unfold erase
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨Nat.find_spec h, fun _ hj => Nat.find_min h hj⟩
    · rintro ⟨hh,hj⟩
      exact le_antisymm (Nat.find_min' h hh) (le_of_not_gt fun ht =>
        hj _ ht (Nat.find_spec h))
  · rename_i h
    exact iff_of_false (by simp) (fun ht => h ⟨_, ht.1⟩)

theorem removal (a : Point ι R B T) (t : ℕ) (ht : t ≤ T) :
    (∃ e, D.erase e a = some t) ↔ D.fresh t ((List.ofFn a.2).take t) a.1 := by
  have he (j : ℕ) (hj : j < t) : ((List.ofFn a.2).take t).take j =
      (List.ofFn a.2).take j := by rw [List.take_take, min_eq_left hj.le]
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨⟨_,rfl,hx⟩,hm⟩ := (D.first e a t).mp h
    refine ⟨hx, fun j hj => ?_⟩
    rw [he j hj]
    exact fun ho hr => hm j hj ⟨hj.le.trans ht, ho, hr⟩
  · rintro ⟨hx,hm⟩
    refine ⟨D.epoch a t, (D.first _ _ _).mpr ⟨⟨ht,rfl,hx⟩, ?_⟩⟩
    rintro j hj ⟨_,ho,hr⟩
    specialize hm j hj
    rw [he j hj] at hm
    exact hm ho hr

/-- The complete epoch span is visible from the current prefix. No
assumption about a later owner is needed. -/
def span (a : Point ι R B T) (birth t : ℕ) : Prop :=
  ∀ j, j ≤ t → (D.epoch a j = D.epoch a t ↔ birth ≤ j)

theorem alive (a : Point ι R B T) (birth t : ℕ) (ht : t ≤ T) (hs : D.span a birth t) :
    (∀ j, birth ≤ j → j ≤ t → ¬ ∃ e, D.erase e a = some j) ↔
      ∀ j, birth ≤ j → j ≤ t → ¬ D.rejects a j := by
  constructor
  · intro h j hj h' hr
    have hh : ∃ r, D.hit (D.epoch a t) a r :=
      ⟨j, h'.trans ht, (hs j h').mpr hj, hr⟩
    have hk : Nat.find hh ≤ t := (Nat.find_min' hh
      ⟨h'.trans ht, (hs j h').mpr hj, hr⟩).trans h'
    exact h _ ((hs _ hk).mp (Nat.find_spec hh).2.1) hk
      ⟨_, by rw [erase, dite_eq_left hh]⟩
  · rintro h j hj h' ⟨e,he⟩
    exact h j hj h' ((D.first e a j).mp he).1.2.2

variable [Fintype B] [Fintype R] [Fintype ι]

theorem row_removal (P : Kernels.Problem Ω Code Q A R Y S) (F : Rule ι Q R Y B σ S)
    (π : Kernels.Law Ω ι) (z : σ) (T : ℕ) :
    rowRemoval P F π z D.fresh T D.erase :=
  fun a _ => D.removal a

theorem mass [Fintype ε] {K : Type*} (H : History (Point ι R B T) K) :
    Journal.erasureMass H D.erase =
      ∑ e, prob H.μ.p (fun a => ∃ t, D.hit e a t) := by
  unfold Journal.erasureMass
  refine sum_congr rfl fun e _ => ?_
  exact congrArg (prob H.μ.p) (funext fun a => propext (D.occurs e a))

end EpochLog
end
end SFM.InformationCost
