module

public import SFM.FiniteMenuContest

/-!
# One public word installs a transport instruction

Draw all trial phases together using a single public letter. Their
addresses can then be bought nonadaptively. The winner is determined
from the aggregate signs. The alarm estimate refers to that winner,
including at zero diameter and on inputs outside the original prior.
-/

@[expose] public section
namespace SFM.BaseField.Instruction
open Finset Kernels FiniteMenu FiniteMenu.Catalogue FiniteMenu.Parameters PriceTransport
open scoped Classical
noncomputable section

variable {α ι : Type} {n : ℕ} {G : Global n} (I : Instruction α ι)

def phases (n : ℕ) := trials (Choice.rounded I.board.lottery) (repeats n+1)

theorem fits (hn : 0 < n) (hb : Fintype.card I.X * I.passes + 2 ≤ G.bound) :
    (I.phases n).support.card ≤ G.letters :=
  Contest.fits hn _ (I.board.lottery_bound.trans hb)

variable [DecidableEq α] (A : ι → Finset α) (proj : Finset α → Addr n)
    (t : Fin (repeats n+1) → ℝ) {h : List (Addr n)}

def needed (t : Fin (repeats n+1) → ℝ) :=
  (List.ofFn t).flatMap (I.physical A proj)

theorem needed_length : (I.needed A proj t).length = I.overhead (repeats n) := by
  have aux (l : List ℝ) : (l.flatMap (I.physical A proj)).length = l.length * (4*I.passes) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,I.physical_length,ih,List.length_cons,
        Nat.succ_mul l.length (4*I.passes),add_comm]
  rw [needed,aux,List.length_ofFn]
  rfl

theorem needed_each (j : Fin (repeats n+1)) :
    I.physical A proj (t j) ⊆ I.needed A proj t :=
  fun _ h => List.mem_flatMap.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,h⟩

def winning (t : Fin (repeats n+1) → ℝ) (f : Finset α → ℝ) :=
  t (Contest.first (I.cost A f ∘ t))

theorem launch (hs : G.Sized) (hi : I.Capped n) (hp : I.passes ≤ G.bound)
    (paid : I.needed A proj t ⊆ h) :
    ∃ read : Menu.Signs G.I → Fin (repeats n+1),
      ∀ (w : Addr n → ℝ) (off : ℝ),
        t (read (observe G.target w h)) =
          I.winning A t (fun a => w (proj a) - off) := by
  have hm (j) : I.capForm A proj (t j) ∈ G.sums := I.cap_mem A proj _ hs hi hp
  have hpaid (j) : (I.capForm A proj (t j)).Supported h :=
    I.cap_paid A proj _ (List.Subset.trans (I.needed_each A proj t j) paid)
  obtain ⟨read,hr⟩ := Contest.read (v := fun j => I.capForm A proj (t j)) hm hpaid
  refine ⟨read,fun w off => ?_⟩
  rw [hr,winning]
  exact congrArg (fun c => t (Contest.first c)) (funext fun j => I.cap_eval A proj (t j) w off)

variable {f : Finset α → ℝ}

theorem failure (hn : 0 < n) (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hf : IsSubmodular f) :
    (I.phases n).mean (fun t =>
      if I.target A f < I.cost A f (I.winning A t f) then 1 else 0) ≤ Parameters.error n := by
  have hu := Contest.fail (Choice.rounded I.board.lottery)
    (I.cost A f) (I.target A f) (repeats n)
  refine hu.trans_le ?_
  have he := Selection.bad_best I.board.lottery
    (fun t x => I.cost A x t) (repeats n) f (I.target A f)
  refine he.symm.trans_le ((I.guarantee A f ha hf (repeats n)).trans ?_)
  exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (Nat.le_succ _)).trans (Parameters.tail hn)

theorem booked (hs : G.Sized) (hi : I.Capped n) (hp : I.passes ≤ G.bound)
    (paid : I.needed A proj t ⊆ h) (j : Fin (repeats n+1)) :
    I.capForm A proj (t j) ∈ G.sums ∧ (I.capForm A proj (t j)).Supported h ∧
      I.physical A proj (t j) ⊆ h := by
  have hu := List.Subset.trans (I.needed_each A proj t j) paid
  exact ⟨I.cap_mem A proj _ hs hi hp,I.cap_paid A proj _ hu,hu⟩

omit [DecidableEq α] in
theorem legal {t : Fin (repeats n+1) → ℝ} (ht : t ∈ (I.phases n).support)
    (j : Fin (repeats n+1)) : I.phase (t j) :=
  Fintype.mem_piFinset.mp ht j

end
end SFM.BaseField.Instruction
