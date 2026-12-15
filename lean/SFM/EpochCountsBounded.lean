module

public import SFM.EpochCountsMemory

/-!
# Finite evaluation of the low counters

The accounting proof assigns a single rank to each label over an entire
trajectory. A local visit can evaluate its piece by scanning just the
finite prefix of its own edge ledger. Simultaneous births use the same
last occupied rank. No rank is needed for labels that have yet to arrive.
-/

@[expose] public section
namespace SFM.EpochCounts.Counter
open Finset
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α] {t : ℕ}

def eligible (owner : α → α) (S : Finset α) :=
  univ.filter (fun i => ∀ j, owner j = owner i → j ∈ S)

def scan (owner : α → α) (V : Fin (t+1) → Finset α) (k : Fin (height α)) :=
  let A := fun j => eligible owner (V j)
  let c := (A (Fin.last t)).card
  univ.filter (fun i => c / 2^k.val % 2 = 1 ∧
    ∃ j : Fin (t+1), i ∈ A j ∧ (∀ v < j, i ∉ A v) ∧
      ((A j).card - 1) / 2^k.val + 1 = c / 2^k.val)

private theorem first (C : Counter α) (P : ℕ → Prop) (h : P t) :
    ∃ u ≤ t, P u ∧ (∀ v, v < u → ¬P v) ∧ C.rankOf P = (C.active u).card - 1 := by
  unfold rankOf
  split
  · next hh => exact ⟨_,Nat.find_min' hh h,Nat.find_spec hh,fun _ hv => Nat.find_min hh hv,rfl⟩
  · next hh => exact (hh ⟨_,h⟩).elim

theorem finite (C : Counter α) (t : ℕ) (k : Fin (height α)) :
    C.bundle t k = scan C.owner (fun j : Fin (t+1) => C.support j.val) k := by
  ext i
  simp only [bundle,scan,mem_filter,mem_univ,true_and]
  change _ ∧ C.rank i / 2^k.val + 1 = _ ↔
    (C.active t).card / 2^k.val % 2 = 1 ∧
    ∃ j : Fin (t+1), i ∈ C.active j.val ∧ (∀ v < j, i ∉ C.active v.val) ∧
      ((C.active j.val).card - 1) / 2^k.val + 1 = (C.active t).card / 2^k.val
  apply and_congr_right
  intro _
  constructor
  · intro he
    have hi := (C.rank_lt t i).mp (block_before he)
    obtain ⟨u,hu,hiu,hm,hr⟩ := first C (fun v => i ∈ C.active v) hi
    refine ⟨⟨u,Nat.lt_succ_of_le hu⟩,hiu,fun v hv => hm v.val hv,?_⟩
    rw [rank,hr] at he
    exact he
  · rintro ⟨j,hj,hv,he⟩
    obtain ⟨u,hu,hiu,_,hr⟩ := first C (fun v => i ∈ C.active v) hj
    have hh : u = j.val := le_antisymm hu (le_of_not_gt fun hlt =>
      hv ⟨_,hlt.trans j.isLt⟩ hlt hiu)
    rw [rank,hr,hh]
    exact he

end
end SFM.EpochCounts.Counter

namespace SFM.Prior.Control.MemoryAt
open Finset Budget RestrictionAudit EpochCounts
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {g : RestrictionAudit.Ground n}
  {s : Scale} {D : Grid s n} (A : MemoryAt s D ι g) (X : ι → SetAt n) (b : ℕ)

/-- The evaluated piece uses only slots indexed by times from zero through
the current visit. Invalid or unused slot kinds are empty. -/
def finitePiece (w : Position D g) :=
  let P := decks D ((EpochCounts.Ground.names g).first (bits X) A.base.μ)
  let V := fun j : Fin (A.t+1) => (A.stack X b).support w.1 j.val
  match w.2 with
  | none => if s.p (-960000) < D.radius w.1 then V (Fin.last A.t) else ∅
  | some (l,f,k) => if D.radius w.1 ≤ s.p (-960000)
      then Counter.scan ((P w.1).owner l f) V k else ∅

theorem piece_eq (w : Position D g) : A.piece X b w = A.finitePiece X b w := by
  rcases w with ⟨j,_|⟨l,f,k⟩⟩
  · rfl
  · simp only [piece,Stack.piece,finitePiece,Counter.finite]
    rfl

end
end SFM.Prior.Control.MemoryAt
