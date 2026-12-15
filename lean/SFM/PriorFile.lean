module

public import SFM.PriorSilentWork
public import SFM.FilterHeight
public import SFM.FilterBoardLocal
public import SFM.EpochCountsInstructions
public import SFM.SlabLocalOrigin

/-!
# Data kept during an epoch

The slab widths are stored by their finite indices in the birth layout.
The current graph, ordinary supports, mark sheets, and watch times have
their own transition rules. The last component is the paid measurement
record, absent until the first installation.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}

structure Widths (n : ℕ) where
  witness : SetAt n
  form : ℕ → Option (Kernels.Form (SetAt n))

namespace Widths

def save {σ : Type} [Fintype σ] (R : SlabLocal.Stored n σ) : Widths n where
  witness := R.witness
  form i := if h : i < Fintype.card σ then
    some (R.width ((Fintype.equivFin σ).symm ⟨i,h⟩)) else none

def read (d : Widths n) (σ : Type) [Fintype σ] (fallback : Kernels.Form (SetAt n)) :
    SlabLocal.Stored n σ where
  witness := d.witness
  width i := (d.form (Fintype.equivFin σ i).val).getD fallback

theorem read_save {σ : Type} [Fintype σ] (R : SlabLocal.Stored n σ)
    (fallback : Kernels.Form (SetAt n)) : (save R).read σ fallback = R := by
  simp [save,read]

end Widths

inductive Phase
  | sampling
  | checking
  | afterMerge
deriving DecidableEq

structure File (s : Scale) {n : ℕ} (G : Grid s n) (ι : Type) [Fintype ι]
    (C : Ground n → Type) (g : Ground n) where
  registers : Registers s G ι g
  store : FilterSweep.Store (Index n) n
  phase : Phase
  widths : Widths n
  cache : Option (C g)

abbrev Desk (T : ℕ) (G : Grid s n) (ι : Type) [Fintype ι] (C : Ground n → Type) :=
  Node T ι (File s G ι C)

namespace File

variable (f : File s G ι C g)

def pending := f.phase = .sampling
def due := f.phase = .afterMerge
abbrev prior := f.registers.frozen.μ

def view (G : Grid s n) (ι : Type) [Fintype ι] (C : Ground n → Type) :
    FilterAccess ι (File s G ι C) where
  prior := prior
  store := File.store
  pending := pending
  due := due

def records (G : Grid s n) (ι : Type) [Fintype ι] (C : Ground n → Type) :
    Access G ι (File s G ι C) := fun _ r => r.registers

def start (G : Grid s n) (C : Ground n → Type) (g : Ground n) (μ : Resample.Law ι)
    {σ : Type} [Fintype σ] (R : SlabLocal.Stored n σ) : File s G ι C g where
  registers := Registers.start s G g μ
  store := FilterSweep.start (Index n) n
  phase := .sampling
  widths := Widths.save R
  cache := none

def ordinary (π : Input n ι) (b t : ℕ) (ν : Resample.Law ι) : File s G ι C g :=
  {f with registers := f.registers.ordinary (target π) b t ν}

def cleanup (π : Input n ι) (b t : ℕ) (ν : Resample.Law ι)
    (E : Epoch g ι)
    (K : FilterSweep.Control.Tick (target π) s f.prior ν E f.store) : File s G ι C g :=
  {f.ordinary π b t ν with
   phase := if K.move = none then .checking else .afterMerge
   store := K.store}

def quiet (π : Input n ι) (b t : ℕ) (ν : Resample.Law ι) : File s G ι C g :=
  {f.ordinary π b t ν with phase := .checking}

end File

open FilterSweep.Control (height)
def priority (π : Input n ι) (u : Desk T G ι C) :=
  if h : u.positive then
    match u.data.stage with
    | .work _ _ E f =>
      if f.pending then n^15 else height (target π) s (u.rows h) E f.store
    | _ => 0
  else 0

theorem priority_le (π : Input n ι) (u : Desk T G ι C) (hn : 2 ≤ n) :
    priority π u ≤ n^20 := by
  have hle : n^15 ≤ n^20 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold priority
  split
  · split
    · split
      · exact hle
      · exact (FilterSweep.Control.height_le _ _ _ _ _ hn).le.trans hle
    · exact Nat.zero_le _
  · exact Nat.zero_le _

end
end SFM.Prior.Control
