module

public import SFM.MeasuredSampleBinDraw

/-!
# The signed price law for a whole bin

On a valid set of calibration records the only error comes from the
bucket pilot. Collection changes and the final strict sort are exact,
and every occupied count group enters the target exactly once.
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh.Bin

open Finset SignBase CountSort PriceTransport Travel
open scoped Classical
noncomputable section

variable {α ι β δ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    [LinearOrder β] [LinearOrder δ] (p : Bin α ι β δ)
    {h : History α} {f : Table α} {n L J : ℕ} {C : ℝ}
    {site : ι → ℕ} {a : Records ι}

def sortedPrice (f : Table α) := group p.rep (greedyOn (CountSort.sorted p.source p.key) (p.table f) univ)
def priceVector (f : Table α) := greedyOn p.source (p.table f) univ
def prices (f : Table α) := group p.rep (p.priceVector f)

variable {p}

omit [LinearOrder δ] in
theorem strict_exact (hj : p.Journal h site) (hf : IsSubmodular f) (i : ι) :
    p.strict f (Bucket.value (p.strictWeight f) i) = p.prices f i - p.sortedPrice f i := by
  unfold strict strictWeight prices priceVector sortedPrice
  rw [Marks.active_moment _ _ (realized (hj.compile p.sub enough) hf), group_diff]
  exact congrArg (fun z => group p.rep z i) (funext (hj.exact p.sub enough hf))

theorem Installed.rows_error (hp : p.Installed h a) (u : Rate ι n L J C)
    (hf : IsSubmodular f) (ha : p.Correct f a L) :
    (∑ i, |p.sortedPrice f i - p.rows a L J f (Bucket.value (p.rowsWeight a L J f) i)|) ≤
      (n : ℝ)^(-C) * p.rowsWeight a L J f := by
  have hm := Marks.relative
    (S := occupied p.key) (M := fun d => p.weight d (a d) L J)
    (v := fun d => p.layer d (a d) L J)
    (fun d hd => ((hp d hd).layer_paid u).nonneg f hf)
    (fun d hd => realized ((hp d hd).layer_paid u).paid hf) (realized (hp.rows_paid u).paid hf)
    (fun d => p.ideal d f) ((n : ℝ)^(-C)) (fun d hd =>
      (hp d hd).layer_error u hf (ha d hd).1)
  have hg (i : ι) : ∑ d ∈ occupied p.key, p.ideal d f i = p.sortedPrice f i :=
    sector_sum p.rep p.source p.key (p.table f) i
  simp only [hg] at hm
  exact hm

theorem Installed.error (hp : p.Installed h a) (u : Rate ι n L J C)
    (hj : p.Journal h site) (hf : IsSubmodular f) (ha : p.Correct f a L) :
    (∑ i, |p.prices f i - p.draw a L J f (Bucket.value (p.total a L J f) i)|) ≤
      (n : ℝ)^(-C) * p.total a L J f := by
  have hw : p.rowsWeight a L J f ≤ p.total a L J f :=
    le_add_of_nonneg_right ((strict_paid hj).nonneg f hf)
  refine le_trans ?_ ((hp.rows_error u hf ha).trans
    (mul_le_mul_of_nonneg_left hw (by positivity)))
  refine sum_le_sum fun i _ => ?_
  unfold draw total
  rw [(hp.rows_paid u).add_moment (strict_paid hj) hf i, strict_exact hj hf i]
  exact le_of_eq (congrArg (fun t : ℝ => |t|) (by ring))

end
end SFM.MeasuredSample.Mesh.Bin

