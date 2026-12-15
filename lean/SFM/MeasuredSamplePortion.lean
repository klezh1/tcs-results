module

public import SFM.MeasuredSampleBin
public import SFM.PriceTransportMarks

/-!
# One active price and one correction inside a count group

The active sample's dummy coordinate is erased, so its error can only
decrease. The independently compiled collection correction has exactly
the missing moment. All coefficients used for mixing are supported in
the history *before* either fresh experiment runs.
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh.Bin

open Finset Kernels SignBase CountSort PriceTransport
open scoped Classical
noncomputable section

structure Rate (ι : Type) [Fintype ι] (n L J : ℕ) (C : ℝ) : Prop where
  size : Fintype.card ι + 1 ≤ n
  logs : n < 2 ^ L
  levels : 0 < L
  exponent : 0 < C
  rounds : (L : ℝ) * (C+1) ≤ J

variable {α ι β δ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    [LinearOrder β] [LinearOrder δ] (p : Bin α ι β δ) (d : ℕ) (a : Record (Option ι))
    {h : History α} {f : Table α} {n L J : ℕ} {C : ℝ}

omit [DecidableEq ι] in
theorem Rate.enough (u : Rate ι n L J C) : Fintype.card (Option ι) ≤ 2^L := by
  simpa using u.size.trans u.logs.le

omit [DecidableEq ι] in
theorem Rate.positive (u : Rate ι n L J C) : 0 < n := (Nat.succ_pos _).trans_le u.size

def direct (L J : ℕ) :=
  fresh (p.route d) (some (p.route d ∅)) a p.target L J

def erase (L J : ℕ) : Goal α (Bucket.Mark ι) :=
  Marks.project id (p.direct d a L J)

def first (L J : ℕ) := allowance (p.route d) (some (p.route d ∅)) a L J

def second (f : Table α) := 2 * charge p.rep p.source (p.part d f)

def adjust (f : Table α) : (Bucket.Mark ι → ℝ) → ℝ :=
  corrected p.rep p.source (gathered p.rep p.target p.source) (p.part d f)

def ideal (f : Table α) (i : ι) := Travel.group p.rep (greedyOn p.source (p.part d f) univ) i
def goal (f : Table α) (i : ι) := greedyOn p.target (p.pool d f) univ (some i)

variable {p d a}

omit [LinearOrder δ] in
theorem Prepared.first_measured (hp : p.Prepared d h a) (L J : ℕ) :
    Measured h (p.first d a L J) := hp.record.allowance _ _

omit [LinearOrder δ] in
theorem Prepared.second_measured (hp : p.Prepared d h a) :
    Measured h (p.second d) := by
  have hu := (image_mapped hp.reads).measured
    (charge_measured p.rep p.source (List.Subset.refl _))
  simp only [p.panel_table] at hu
  exact hu.twice

theorem Prepared.erase_paid (hp : p.Prepared d h a) (hsize : Fintype.card (Option ι) ≤ 2^L)
    (J : ℕ) : Compiles h (sampleCost L J) (discrete α (Bucket.Mark ι)) (p.erase d a L J) :=
  Marks.project_paid _ _ (hp.record.fresh (p.route_sub d) _ _ hsize)

theorem Prepared.adjust_paid (hp : p.Prepared d h a) :
    Compiles h (8 * depth ι + 4) (discrete α (Bucket.Mark ι)) (p.adjust d) := by
  have hu := (corrected_paid p.rep p.source (gathered p.rep p.target p.source)
    (List.Subset.refl _)).project_discrete (image_mapped hp.reads) (p.panel_sub d)
  simp only [p.panel_table] at hu
  exact hu

variable (p d a)

omit [LinearOrder β] [LinearOrder δ] in
theorem first_nonneg (L J : ℕ) (f : Table α) : 0 ≤ p.first d a L J f :=
  allowance_nonneg _ _ _ _ _ _

omit [LinearOrder δ] [Fintype α] in
theorem second_nonneg (hf : IsSubmodular f) : 0 ≤ p.second d f :=
  mul_nonneg (by norm_num) (charge_nonneg _ _ (p.part_sub d hf))

omit [Fintype α] in
theorem adjust_exact (hf : IsSubmodular f) (i : ι) :
    p.adjust d f (Bucket.value (p.second d f) i) = p.ideal d f i - p.goal d f i := by
  unfold adjust second ideal goal pool
  rw [corrected_exact _ _ _ (p.part_sub d hf), gathered_price _ p.target p.source]

omit [LinearOrder β] in
theorem erase_moment (L J : ℕ) (f : Table α) (i : ι) (w : ℝ) :
    p.erase d a L J f (Bucket.value w i) = p.direct d a L J f (Bucket.value w (some i)) := by
  unfold erase Marks.project
  refine congrArg (p.direct d a L J f) ?_
  funext z
  rcases z with _ | ⟨_ | j,t⟩ <;> simp [Marks.send, Bucket.value]

omit [LinearOrder β] in
theorem erase_error (u : Rate ι n L J C) (hf : IsSubmodular f)
    (ha : p.benchmark d f ≤ p.stored d a f) :
    (∑ i, |p.goal d f i - p.erase d a L J f (Bucket.value (p.first d a L J f) i)|) ≤
      (n : ℝ)^(-C) * p.stored d a f := by
  have hm : Bucket.benchmark p.target
      (FiniteMenu.localTable (p.route d) (some (p.route d ∅)) f) ≤
      saved (p.route d) (some (p.route d ∅)) a f := by
    rw [p.route_table]
    exact ha
  have hu := fresh_accuracy p.target (p.route_sub d f hf) (by simp) u.positive
    (by simpa using u.size) u.logs u.levels u.exponent u.rounds hm
  rw [Fintype.sum_option] at hu
  refine le_trans ?_ ((le_add_of_nonneg_left (abs_nonneg _)).trans hu)
  refine sum_le_sum fun i _ => ?_
  rw [p.erase_moment, abs_sub_comm, p.route_table]
  exact le_rfl

end
end SFM.MeasuredSample.Mesh.Bin
