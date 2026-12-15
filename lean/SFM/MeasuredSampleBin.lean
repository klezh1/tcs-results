module

public import SFM.MeasuredSampleEndpoint
public import SFM.MeasuredSampleRecord
public import SFM.MeasuredSampleMapped
public import SFM.PriceTransportProjection

/-!
# Measured data for a single bin

The same bin is represented both by its mathematical minor and by an
address map on the physical table. Count groups and their active
quotients remain normalized minors with a single shared offset.
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh

open Finset Kernels FiniteMenu SignBase CountSort PriceTransport
open scoped Classical
noncomputable section

structure Bin (α ι β δ : Type) [DecidableEq α] [DecidableEq ι] where
  table : Table α → Table ι
  locate : Finset ι → Finset α
  price : ∀ f U, table f U = f (locate U) - f (locate ∅)
  sub : ∀ f, IsSubmodular f → IsSubmodular (table f)
  source : ι ↪ β
  target : Option ι ↪ δ
  rep : ι → Option ι
  key : ι → ℕ

namespace Bin

variable {α ι β δ : Type} [DecidableEq α] [DecidableEq ι]
    (p : Bin α ι β δ) {f : Table α} {h : History α}

theorem zero (f : Table α) : p.table f ∅ = 0 := by rw [p.price, sub_self]

variable [Fintype α] [Fintype ι] (d : ℕ)

/-- Addresses for one count group and its active quotient. -/
def panel (S : Finset ι) := p.locate (slice p.key d S)
def route (S : Finset (Option ι)) := p.panel d (address p.rep S)

def part (f : Table α) := sector p.key d (p.table f)
def pool (f : Table α) := active p.rep (p.part d f)

omit [Fintype α] in
theorem part_sub (hf : IsSubmodular f) : IsSubmodular (p.part d f) :=
  sector_submodular _ _ (p.sub f hf)

omit [Fintype α] in
theorem pool_sub (hf : IsSubmodular f) : IsSubmodular (p.pool d f) :=
  active_submodular _ (p.part_sub d hf)

theorem panel_table (f : Table α) :
    localTable (p.panel d) (some (p.panel d ∅)) f = p.part d f := by
  funext S
  simp only [local_some, panel, part, sector, p.price]
  rw [show slice p.key d ∅ = top p.key (d+1) by simp [slice]]
  ring

theorem route_table (f : Table α) :
    localTable (p.route d) (some (p.route d ∅)) f = p.pool d f := by
  funext S
  rw [pool, active_address, ← p.panel_table d f]
  simp only [local_some, route]
  ring

theorem panel_sub (f : Table α) (hf : IsSubmodular f) :
    IsSubmodular (localTable (p.panel d) (some (p.panel d ∅)) f) := by
  rw [p.panel_table]
  exact p.part_sub d hf

theorem route_sub (f : Table α) (hf : IsSubmodular f) :
    IsSubmodular (localTable (p.route d) (some (p.route d ∅)) f) := by
  rw [p.route_table]
  exact p.pool_sub d hf

variable [LinearOrder β] [LinearOrder δ]

def correctionReads := imageReads (p.panel d) (reads p.rep p.source)

omit [Fintype α] [LinearOrder δ] in
theorem reads_size : (p.correctionReads d).length = 4 * depth ι + 1 := by
  simp [correctionReads, imageReads, reads_length]

/-- The two paid ingredients are independent. The record is reused and
the four corners for each separating mask determine the correction cap. -/
structure Prepared (h : History α) (a : Record (Option ι)) : Prop where
  record : Ready (p.route d) (some (p.route d ∅)) h a
  reads : p.correctionReads d ⊆ h

variable {p d} {a : Record (Option ι)}

omit [LinearOrder δ] in
theorem Prepared.mono {t : History α} (hp : p.Prepared d h a) (ht : h ⊆ t) :
    p.Prepared d t a := ⟨hp.record.mono ht,fun {_} hx => ht (hp.reads hx)⟩

variable (p d)

def calibration (L R k : ℕ) := setup (p.route d) L R k
def recordDecoder := within (p.route d) (some (p.route d ∅)) (scalar (Option ι))
def stored (a : Record (Option ι)) := saved (p.route d) (some (p.route d ∅)) a
def benchmark (f : Table α) := Bucket.benchmark p.target (p.pool d f)

omit [LinearOrder β] [LinearOrder δ] in
theorem calibration_paid (L R k : ℕ) :
    Compiles h (setupCost L R k) (p.recordDecoder d) (p.calibration d L R k) :=
  setup_paid _ (p.route_sub d) _ _ _

omit [LinearOrder β] in
theorem calibration_accuracy {n L R k : ℕ} {C : ℝ} (hf : IsSubmodular f)
    (hn : 0 < n) (hN : Fintype.card ι + 1 ≤ n) (hsize : n < 2 ^ L) (hL : 0 < L)
    (hR : 16 ≤ R) (hC : 0 < C) (hk : (L : ℝ) * C ≤ k) :
    p.calibration d L R k f (Bucket.outside (p.benchmark d f)
      (Bucket.limit L (p.benchmark d f))) ≤ (n : ℝ)^(-C) := by
  have hu := setup_accuracy p.target (p.route_sub d f hf) hn
    (by simpa using hN) hsize hL hR hC hk
  dsimp only at hu
  rw [p.route_table] at hu
  exact hu

end Bin
end
end SFM.MeasuredSample.Mesh

