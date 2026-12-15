module

public import SFM.FiniteMenuJoint
public import SFM.FiniteMenuInstructionWords

/-!
# Simultaneous installation of a comparison list

A batch can share the calibration of identical instructions.
The complete list of requests depends only on the public word.
One sign vector at the end therefore suffices for all winners.
-/

@[expose] public section
namespace SFM.FiniteMenu.Schedule
open Finset Parameters Catalogue PriceTransport BaseField
open scoped Classical
noncomputable section

variable {n : ℕ} {α ι : Type} (a : List (Instruction α ι))

abbrev Word (a : List (Instruction α ι)) (n : ℕ) :=
  ↥a.toFinset → Fin (repeats n + 1) → ℝ

def law (n : ℕ) :=
  Joint.product (fun i : ↥a.toFinset => i.val.phases n)

theorem count {G : Global n} (hn : 0 < n) (hc : capacity n ≤ G.bound)
    (ha : a.length ≤ n^50)
    (hp : ∀ I ∈ a, Fintype.card I.X * I.passes + 2 ≤ n^64) :
    (law a n).support.card ≤ G.letters := by
  refine G.packet_card hn _ hc ?_ ?_
  · rw [Fintype.card_coe]
    exact (List.toFinset_card_le a).trans ha
  intro i
  have hm := i.val.board.lottery_bound.trans (hp _ (List.mem_toFinset.mp i.property))
  simp only [Instruction.phases,trials,Fintype.card_piFinset_const]
  exact Nat.pow_le_pow_left hm _

def slice (z : Word a n) (I : Instruction α ι) :=
  if h : I ∈ a.toFinset then z ⟨I,h⟩ else fun _ => 0

theorem slice_eq (z : Word a n) (i : ↥a.toFinset) : slice a z i.val = z i :=
  dite_eq_left i.property

variable [DecidableEq α] (A : ι → Finset α) (proj : Finset α → Addr n)

def addresses (z : Word a n) := a.flatMap fun I => I.needed A proj (slice a z I)

theorem address_count (z : Word a n) :
    (addresses a A proj z).length = (a.map (fun I => I.overhead (repeats n))).sum := by
  rw [addresses,List.length_flatMap]
  simp only [Instruction.needed_length]

theorem included (z : Word a n) {I : Instruction α ι} (hi : I ∈ a) :
    I.needed A proj (slice a z I) ⊆ addresses a A proj z :=
  fun _ h => List.mem_flatMap.mpr ⟨I,hi,h⟩

def time (z : Word a n) (f : Finset α → ℝ) (I : Instruction α ι) :=
  I.winning A (slice a z I) f

theorem legal {z : Word a n} (hz : z ∈ (law a n).support) (f : Finset α → ℝ)
    (I : Instruction α ι) (hi : I ∈ a) : I.phase (time a A z f I) := by
  have ht := Joint.supported _ hz (⟨I,List.mem_toFinset.mpr hi⟩ : ↥a.toFinset)
  rw [time,Instruction.winning,slice,dite_eq_left (List.mem_toFinset.mpr hi)]
  exact I.legal ht _

variable {h : List (Addr n)} {G : Global n}

theorem select (hs : G.Sized)
    (hi : ∀ I ∈ a, I.Capped n) (hp : ∀ I ∈ a, I.passes ≤ G.bound)
    (z : Word a n) (paid : addresses a A proj z ⊆ h) :
    ∃ select : Kernels.Menu.Signs G.I → Instruction α ι → ℝ,
      (∀ v I, I ∈ a → I.physical A proj (select v I) ⊆ h) ∧
      ∀ (w : Addr n → ℝ) (off : ℝ) (I : Instruction α ι), I ∈ a →
        select (observe G.target w h) I = time a A z (fun u => w (proj u)-off) I := by
  have cover (I : Instruction α ι) (hI : I ∈ a) :=
    List.Subset.trans (included a A proj z hI) paid
  have ex (I : Instruction α ι) (hI : I ∈ a) :=
    I.launch A proj (slice a z I) hs (hi I hI) (hp I hI) (cover I hI)
  choose read hr using ex
  let t (v : Kernels.Menu.Signs G.I) (I : Instruction α ι) :=
    if hI : I ∈ a then slice a z I (read I hI v) else 0
  refine ⟨t,fun v I hI => ?_,fun w off I hI => ?_⟩
  · rw [show t v I = _ from dite_eq_left hI]
    exact List.Subset.trans (I.needed_each _ _ _ _) (cover I hI)
  · rw [show t _ I = _ from dite_eq_left hI]
    exact hr I hI w off

def alarm (z : Word a n) (f : Finset α → ℝ) :=
  ∃ i : ↥a.toFinset, i.val.target A f < i.val.cost A f (time a A z f i.val)

theorem error_bound (hn : 0 < n) (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    {f : Finset α → ℝ} (hf : IsSubmodular f) :
    (law a n).mean (fun z => if alarm a A z f then 1 else 0) ≤
      (a.length : ℝ) * Parameters.error n := by
  let E (i : ↥a.toFinset) (u : Fin (repeats n+1) → ℝ) :=
    i.val.target A f < i.val.cost A f (i.val.winning A u f)
  have he (z : Word a n) : alarm a A z f ↔ ∃ i, E i (z i) := by
    simp only [alarm,time,slice_eq,E]
  simp only [he]
  refine (Joint.alarm (fun i : ↥a.toFinset => i.val.phases n) E
    (fun _ => Parameters.error n) (fun i => i.val.failure A hn ha hf)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (List.toFinset_card_le a)) (error_nn _)

end
end SFM.FiniteMenu.Schedule
