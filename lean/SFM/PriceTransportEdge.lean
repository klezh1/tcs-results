module

public import SFM.PriceTransportProjection
public import SFM.PriceTransportPolicy

/-!
# A displacement from one signed mark

A mark at an active child sends its price to that child from the
representative of its parent. The same kernel can be used at any
measured scalar magnitude, which is needed after cap-weighted mixing.
-/

@[expose] public section
namespace SFM.PriceTransport.Edge
open Finset MeasuredSample Slab SlabSlack Bucket
open scoped Classical
noncomputable section

variable {α ι : Type} (p : ι → Option ι) (M : Table α → ℝ)
    (v : Goal α (Bucket.Mark ι))

def child : Bucket.Mark ι → Option ι
  | none => none
  | some (i,_) => some i

def parent : Bucket.Mark ι → Option ι
  | none => none
  | some (i,_) => p i

def coef (x : ℝ) : Bucket.Mark ι → ℝ
  | none => 0
  | some (_,b) => if b then x else -x

def read (x : ℝ) (z : Bucket.Mark ι) : Reading (Option ι) :=
  ((child z,parent p z),coef x z)

theorem paid [Fintype α] [DecidableEq α] {h : History α} {q : ℕ}
    (hm : Measured h M) (hv : Compiles h q (discrete α (Bucket.Mark ι)) v) :
    Compiles h q (reader α (Option ι)) (fun f g => v f (fun z => g (read p (M f) z))) := by
  refine hv.continue_fixed (k := fun z f g => g (read p (M f) z)) (d := 0) ?_
  intro l hl z
  have hc : Measured l (fun f => coef (M f) z) := by
    rcases z with _ | ⟨i,b⟩
    · exact Measured.zero _
    · cases b
      · exact (hm.mono hl).neg
      · exact hm.mono hl
  exact return_pair (x := child z) (y := parent p z) hc

variable [Fintype ι]

def draw : PairDraw (Table α) (Option ι) :=
  PairDraw.make (probability v) (fun _ _ => 0)
    (fun _ => child) (fun _ => parent p) (fun f => coef (M f))

variable {ν : SlabSlack.Law (Table α)} {f : Table α}

theorem valid (hv : ∀ f ∈ ν.support, Realized v f) : (draw p M v).Valid ν :=
  PairDraw.valid_make _ _ _ _ _ (fun f hf => (hv f hf).nn) (fun f hf => (hv f hf).sum)

theorem payoff (hv : Realized v f) (g : Reading (Option ι) → ℝ) :
    (draw p M v).payoff f g = v f (fun z => g (read p (M f) z)) := by
  rw [draw, PairDraw.payoff_make]
  exact hv.law _

theorem zero (hz : M f = 0) (k : Fin (draw p M v).n) :
    (draw p M v).coeff f k = 0 := by
  suffices hh : ∀ z : Bucket.Mark ι, coef (M f) z = 0 from hh ((Fintype.equivFin _).symm k)
  rintro (_|⟨j,b⟩)
  · rfl
  · simp [coef,hz]

theorem bound (D : Option ι → Option ι → ℝ) {R : ℝ} (hr : 0 ≤ R)
    (hc : ∀ i, D (some i) (p i) ≤ R) (hm : 0 ≤ M f) (k : Fin (draw p M v).n) :
    |(draw p M v).coeff f k| * D ((draw p M v).left f k) ((draw p M v).right f k) ≤
      R * M f := by
  suffices hh : ∀ z, |coef (M f) z| * D (child z) (parent p z) ≤ R * M f
    from hh ((Fintype.equivFin _).symm k)
  rintro (_|⟨j,b⟩)
  · simpa only [coef, abs_zero, zero_mul] using mul_nonneg hr hm
  · rw [coef, child, parent]
    have he : |if b = true then M f else -M f| = M f := by
      split <;> simp [abs_of_nonneg hm]
    rw [he,mul_comm R]
    exact mul_le_mul_of_nonneg_left (hc j) hm

variable [DecidableEq ι]

private theorem edge_value (z : Bucket.Mark ι) (x : ℝ) (i : Option ι) :
    signedPair (child z) (parent p z) (coef x z) i =
      ∑ k, signedPair (some k) (p k) (Bucket.value x k z) i := by
  rcases z with _|⟨j,b⟩
  · simp [coef,signedPair,Bucket.value]
  · rw [sum_eq_single j]
    · simp [child,parent,coef,Bucket.value]
    · exact fun k _ h => by simp [Bucket.value,Ne.symm h,signedPair]
    · simp

theorem mean (hv : Realized v f) (i : Option ι) :
    (draw p M v).mean f i =
      Travel.edge p (fun k => v f (Bucket.value (M f) k)) i := by
  rw [draw, PairDraw.mean_make]
  simp_rw [edge_value, mul_sum]
  rw [sum_comm]
  unfold Travel.edge
  refine sum_congr rfl fun k _ => ?_
  change _ = signedPair _ _ (v f (Bucket.value (M f) k)) i
  rw [← hv.law]
  unfold signedPair
  split_ifs <;> simp

end
end SFM.PriceTransport.Edge
