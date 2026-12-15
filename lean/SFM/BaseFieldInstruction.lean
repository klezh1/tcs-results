module

public import SFM.BaseFieldFit
public import SFM.BaseFieldWithin
public import SFM.PriceTransportSimultaneous

/-!
# One public calibration and its possible endpoint change

A comparison can be installed before its target order is chosen. The
readings and the calibration threshold use only its reference order.
A target preserving the order inside each tile determines the actual
price change sampled later. Every legal phase provides the path and the
cap. The probability of overspending the analytical target is a separate
claim about the installation.
-/

@[expose] public section
namespace SFM.BaseField
open Finset PriceTransport Interleave MeasuredSample
noncomputable section

structure Instruction (α ι : Type) where
  pre : Finset α
  old : List ι
  newOrder : List ι
  X : Type
  [finite : Fintype X]
  [eq : DecidableEq X]
  tile : ι → X
  distance : X → X → ℝ
  geometry : Anchor.Geometry univ distance
  depth : ℕ
  board : Fields X distance depth
  rational : ∀ t, (board.pilot tile t).Rational
  stable : Path.Within tile old newOrder

attribute [instance] Instruction.finite Instruction.eq

namespace Instruction
variable {α ι : Type} [DecidableEq α] (I : Instruction α ι)
  (A : ι → Finset α) (f : Finset α → ℝ)

def pilot (t : ℝ) := I.board.pilot I.tile t

def cost (t : ℝ) := (I.pilot t).cap A I.pre I.old f

def passes := PriceTransport.passes (Fintype.card I.X) I.depth

def target :=
  8 * (I.passes : ℝ) * diameter I.distance (quotient A I.pre I.old I.tile f)

def overhead (r : ℕ) := Board.overhead I.X I.depth r

def setup (r : ℕ) := I.board.setup A I.pre I.old I.tile r

def reads (t : ℝ) := (I.pilot t).reads A I.pre I.old

def phase (t : ℝ) := t ∈ I.board.lottery.support

def Valid (D : ι → ι → ℝ) (d : ℝ) :=
  I.old.Nodup ∧ Disjoint I.pre (cover A I.old) ∧
  ∀ t, I.phase t → (I.pilot t).FitsOn I.old D ∧
    ∀ k < (I.pilot t).len, d ≤ (I.pilot t).radius k

omit [DecidableEq α] in
theorem perm : I.old.Perm I.newOrder := I.stable.perm

omit [DecidableEq α] in
theorem separates {t : ℝ} (ht : I.phase t) :
    Path.Separates (I.pilot t).mask I.old I.tile (I.pilot t).len :=
  I.board.separates I.tile t (I.board.range_of_mem t ht) _

omit [DecidableEq α] in
theorem length (t : ℝ) : (I.pilot t).len = I.passes := I.board.length I.tile t

theorem read_count (t : ℝ) : (I.reads A t).length = 4 * I.passes := by
  rw [reads,Pilot.reads_length,I.length]

theorem nonnegative (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hf : IsSubmodular f) (t : ℝ) : 0 ≤ I.cost A f t :=
  (I.pilot t).cap_nonneg A I.pre I.old ha hf

theorem guarantee (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hf : IsSubmodular f) (r : ℕ) :
    I.setup A r f (fun t => if I.target A f < I.cost A f t then 1 else 0) ≤
      (1/2 : ℝ)^(r+1) :=
  I.board.guarantee A I.pre I.old I.tile I.geometry ha r f hf

theorem continuation [Fintype α] {β : Type} {h : History α} {q : ℕ}
    {D : Decoder α β} (r : ℕ) (v : ℝ → Goal α β)
    (hv : ∀ t, I.phase t → ∀ l : History α, h ⊆ l →
      I.reads A t ⊆ l → Compiles l q D (v t)) :
    Compiles h (q + I.overhead r) D (fun f z => I.setup A r f (fun t => v t f z)) :=
  I.board.continuation A I.pre I.old I.tile I.rational r v hv

theorem compile_setup [Fintype α] {h : History α} (r : ℕ) :
    Compiles h (I.overhead r) (pair (discrete α ℝ) (scalar α))
      (fun f z => I.setup A r f (fun t => z (t,I.cost A f t))) :=
  I.board.compile_setup A I.pre I.old I.tile I.rational r

end Instruction
end
end SFM.BaseField
