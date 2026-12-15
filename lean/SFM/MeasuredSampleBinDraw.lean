module

public import SFM.MeasuredSampleTimedLayer
public import SFM.PriceTransportTimedCount

/-!
# A single paid signed mark for a whole bin

One mixture ranges over the occupied count groups. The other branch
reverses the strict count sort by a prefix sampler. The public history
must already contain the installed records, mask-corner values, and
the endpoint and tie data in the count journal.
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh.Bin

open Finset SignBase CountSort PriceTransport
open scoped Classical
noncomputable section

abbrev Records (ι : Type) := ℕ → Record (Option ι)

variable {α ι β δ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    [LinearOrder β] [LinearOrder δ] (p : Bin α ι β δ) (a : Records ι)
    {h : History α} {f : Table α} {n L J : ℕ} {C : ℝ}

def Installed (h : History α) (a : Records ι) : Prop :=
  ∀ d ∈ occupied p.key, p.Prepared d h (a d)

def Correct (f : Table α) (a : Records ι) (L : ℕ) : Prop :=
  ∀ d ∈ occupied p.key, p.benchmark d f ≤ p.stored d (a d) f ∧
    p.stored d (a d) f ≤ Bucket.limit L (p.benchmark d f)

def rowsWeight (L J : ℕ) := Marks.total (occupied p.key) (fun d => p.weight d (a d) L J)
def rows (L J : ℕ) : Scalar α ι :=
  Marks.mix (occupied p.key) (fun d => p.weight d (a d) L J) (fun d => p.layer d (a d) L J)
def strictWeight := CountMotion.cap p.source p.key p.table
def strict : Scalar α ι :=
  Marks.project p.rep (CountMotion.draw p.source p.key p.table)

def total (L J : ℕ) (f : Table α) := p.rowsWeight a L J f + p.strictWeight f
def draw (L J : ℕ) : Scalar α ι :=
  join (p.rowsWeight a L J) p.strictWeight (p.rows a L J) p.strict

def calls (ι : Type) [Fintype ι] (L J : ℕ) := max (layerCost ι L J) (3 * depth ι)
def bits (L J : ℕ) :=
  max (layerBits ι L J + (occupied p.key).card)
    (depth ι + 1 + (CountMotion.names p.key).card) + 2

omit [DecidableEq ι] in
theorem enough : Fintype.card ι ≤ 2 ^ depth ι :=
  (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)

variable {p a} {site : ι → ℕ}

omit [LinearOrder δ] in
theorem Installed.mono {l : History α} (hp : p.Installed h a) (hl : h ⊆ l) :
    p.Installed l a := fun _ hd => (hp _ hd).mono hl

theorem Installed.rows_timed (hp : p.Installed h a) (u : Rate ι n L J C) :
    Timed h (layerCost ι L J) (layerBits ι L J + (occupied p.key).card)
      (discrete α (Bucket.Mark ι)) (p.rows a L J) :=
  Marks.timed (fun d hd => ((hp d hd).layer_paid u).measured)
    (fun f hf d hd => ((hp d hd).layer_paid u).nonneg f hf)
    (fun d hd => (hp d hd).layer_timed u)

theorem Installed.rows_paid (hp : p.Installed h a) (u : Rate ι n L J C) :
    Piece h (layerCost ι L J) (p.rowsWeight a L J) (p.rows a L J) :=
  ⟨Marks.measured (fun d hd => ((hp d hd).layer_paid u).measured),
    fun f hf => Marks.nonneg (fun d hd => ((hp d hd).layer_paid u).nonneg f hf),
    (hp.rows_timed u).compiles⟩

abbrev Journal (p : Bin α ι β δ) (h : History α) (site : ι → ℕ) :=
  CountMotion.Journal h p.source site p.key p.table

omit [LinearOrder δ] in
theorem strict_timed (hj : p.Journal h site) :
    Timed h (3 * depth ι) (depth ι + 1 + (CountMotion.names p.key).card)
      (discrete α (Bucket.Mark ι)) p.strict :=
  Marks.timed_project p.rep (hj.timed p.sub enough)

omit [LinearOrder δ] in
theorem strict_paid (hj : p.Journal h site) :
    Piece h (3 * depth ι) p.strictWeight p.strict :=
  ⟨hj.cap_measured,fun f hf => CountMotion.cap_nonneg _ _ _ (p.sub f hf),
    (strict_timed hj).compiles⟩

theorem Installed.timed (hp : p.Installed h a) (u : Rate ι n L J C) (hj : p.Journal h site) :
    Timed h (calls ι L J) (p.bits L J) (discrete α (Bucket.Mark ι)) (p.draw a L J) :=
  join_timed (hp.rows_paid u) (strict_paid hj) (hp.rows_timed u) (strict_timed hj)

theorem Installed.paid (hp : p.Installed h a) (u : Rate ι n L J C) (hj : p.Journal h site) :
    Piece h (calls ι L J) (p.total a L J) (p.draw a L J) :=
  (hp.rows_paid u).add (strict_paid hj)

end
end SFM.MeasuredSample.Mesh.Bin
