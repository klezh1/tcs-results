module

public import SFM.PriceTransportBundleEstimate
public import SFM.MeasuredSampleBinScore
public import SFM.MeasuredSampleBinRep

/-!
# A plain-bin family from the measured score array

A row stores the local labels of a bin and its two orders. Its minor
is exactly the difference of the physical table values indexed by
the prefix and the extended prefix. The union of the rows therefore
recovers the source priority with a stable count sort inside each tie.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset MeasuredSample Repair Repair.Phases Repair.Phases.Scores SignBase CountSort
open scoped Classical
noncomputable section

structure Rows (α ι β δ Z : Type) [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    [Fintype Z] [LinearOrder β] [LinearOrder δ]
    (τ : ℕ → Type) [∀ b, Fintype (τ b)] [∀ b, DecidableEq (τ b)] where
  scores : Scores ι (Signs Z)
  phase : ℝ
  emb : ∀ b, τ b ↪ ι
  bins : ∀ b, scores.InBin phase (emb b) b
  proj : Finset ι → Finset α
  sub : ∀ f, IsSubmodular f → IsSubmodular (f ∘ proj)
  priority : ι ↪ β
  target : ∀ b, Option (τ b) ↪ δ
  radii : ι → ℝ
  width : ℝ

namespace Rows
open MeasuredSample.Mesh MeasuredSample.Mesh.Bin
variable {α ι β δ Z : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    [Fintype Z] [LinearOrder β] [LinearOrder δ]
    {τ : ℕ → Type} [∀ b, Fintype (τ b)] [∀ b, DecidableEq (τ b)]
    (A : Rows α ι β δ Z τ)

def table (f : Table α) (S : Finset ι) := f (A.proj S) - f (A.proj ∅)
def key := A.scores.raw .bin A.phase
def names := occupied A.key
def masks := A.scores.masks A.phase
def count := CountSort.count A.masks
def order := sorted (sorted A.priority A.count) A.scores.pos
def base (f : Table α) := greedyOn (sorted A.priority A.scores.pos) (A.table f) univ
def arranged (f : Table α) := greedyOn A.order (A.table f) univ
def rep := labels A.priority A.radii A.width A.scores A.phase
def row (b : ℕ) := ofScores A.scores A.phase b (A.emb b) A.proj A.sub
    ((A.emb b).trans A.priority) (A.target b) (restrictRep (A.emb b) A.rep)
def cardinal (Z : Type) [Fintype Z] := Fintype.card Z * 8 + 1

theorem normalized (f : Table α) : A.table f ∅ = 0 := sub_self _

theorem submodular {f : Table α} (hf : IsSubmodular f) : IsSubmodular (A.table f) := by
  intro X Y
  have hs := A.sub f hf X Y
  simp only [Function.comp_apply] at hs
  unfold table
  linarith only [hs]

theorem minor_eq (f : Table α) (b : ℕ) :
    (A.row b).table f = minor (A.emb b) (A.table f) (earlier A.key b) := by
  funext S
  change f (A.proj (earlier A.key b ∪ S.map (A.emb b))) - f (A.proj (earlier A.key b)) = _
  unfold SignBase.minor table
  ring

theorem rank_eq (b : ℕ) (i j : τ b) :
    (A.row b).source i < (A.row b).source j ↔ A.order (A.emb b i) < A.order (A.emb b j) := by
  simp only [row,ofScores,Scores.source,order,sorted_lt,restrictCount,Function.comp_apply,
    Function.Embedding.trans_apply]
  rfl

variable (hp : Monotone A.scores.plain)
include hp

theorem key_mono (i j : ι) (h : A.order i < A.order j) : A.key j ≤ A.key i := by
  have hs : A.scores.pos j ≤ A.scores.pos i :=
    ((sorted_lt _ _ _ _).mp h).elim le_of_lt (fun h => h.1.ge)
  exact PriceTransport.Mesh.key_mono (hp hs) _ _

theorem prices (f : Table α) (b : ℕ) :
    (A.row b).priceVector f = A.arranged f ∘ A.emb b := by
  funext i
  rw [priceVector,A.minor_eq]
  exact Binning.minor_price (k := A.key) (e := A.emb) A.bins (A.key_mono hp)
    _ (A.rank_eq b) i

theorem energy {f : Table α} (hf : IsSubmodular f) :
    ∑ b ∈ A.names, CountSort.energy (A.scores.restrictMasks A.phase (A.emb b))
      ((A.row b).table f) ((A.row b).priceVector f) ≤
      CountSort.energy A.masks (A.table f) (A.base f) := by
  simp_rw [A.prices hp f,A.minor_eq f]
  refine (Binning.local_budget A.masks (k := A.key) (e := A.emb) A.bins
    (A.key_mono hp) (A.submodular hf) (A.normalized f) A.names).trans ?_
  exact Binning.within_ties A.priority A.scores.pos A.masks (A.submodular hf) (A.normalized f)

variable (hb : A.scores.Balanced)
include hb

theorem grouped (f : Table α) (i : ι) :
    ∑ b ∈ A.names, Binning.inject (A.emb b) ((A.row b).prices f) i =
      Travel.group A.rep (A.arranged f) i := by
  simp only [Bin.prices,A.prices hp f]
  exact Binning.group_sum (k := A.key) (e := A.emb) A.bins
    (labels_bin A.priority A.radii A.width hb A.phase)
    (u := fun b => (A.row b).rep) (fun b => restrict_some (A.emb b) A.rep) _ _

theorem mass (f : Table α) :
    ∑ b ∈ A.names, Travel.mass (A.row b).rep ((A.row b).priceVector f) =
      Travel.mass A.rep (A.arranged f) := by
  simp only [A.prices hp f]
  exact Binning.mass_sum (k := A.key) (e := A.emb) A.bins
    (labels_bin A.priority A.radii A.width hb A.phase)
    (u := fun b => (A.row b).rep) (fun b => restrict_some (A.emb b) A.rep) _

end Rows
end
end SFM.PriceTransport
