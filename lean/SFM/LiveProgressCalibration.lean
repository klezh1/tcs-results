module

public import SFM.LiveProgressProfile
public import SFM.LiveProgressExposure
public import SFM.LiveProgressAuxiliary

/-!
# From measured sparse strips to the exposure and transport cap

Both estimates use the same primary list and the same activated strips.
The auxiliary fields are charged by convexity in the full metric.
Nothing in the conclusion requires measuring the individual auxiliary
widths or evaluating the full transport cost.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab SlabSlack
noncomputable section

variable {α ι σ β Ω Z I X : Type*} {U : Type} {H : U → Type} {W : ∀ i, H i → Type}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}

namespace Frame

theorem control (s : Budget.Scale) {κ L : ℝ} (hκ : κ ≤ s.p (-1024))
    (hL : 0 ≤ L) (hl : L ≤ s.p 1) : κ * s.p 65 * (2 * L) ≤ s.p 65 := by
  have hc : 2 * L ≤ s.p 1024 := by
    linarith only [hl, s.step_le (show (1 : ℤ) < 1024 by decide), s.nn 1]
  have hk := mul_le_mul hκ hc (mul_nonneg zero_le_two hL) (s.nn _)
  rw [s.mul, show s.p (-1024 + 1024) = 1 from s.pzero] at hk
  rw [mul_right_comm]
  exact mul_le_of_le_one_left (s.nn _) hk

variable {A : Frame D r t Ω} [Fintype Z] [Nonempty Z] [Fintype U]
  [∀ i, Fintype (H i)] [∀ i j, Fintype (W i j)]
  {z : Z → ι → ℝ} {v : U → ι → ℝ}
  {B : ∀ i j, A.Windows (W i j)} {height : ∀ i, H i → ℝ}
  {b : ∀ i j, W i j → Ω → ℝ}
  {G : Geometry D t A.p (Z ⊕ U)} {s : Budget.Scale}

namespace Profile
variable (P : A.Profile z v B height b)
  (hg : G.fields = Sum.elim z v)

include hg in
theorem energy_eq (o : Ω) : G.energy (A.V o) = A.integral z o + A.integral v o := by
  change A.integral G.fields o = _
  rw [A.split_integral, hg]
  rfl

include P hg

theorem comparison (o : Ω) (ho : o ∈ A.ν.support) :
    A.B o ≤ G.energy (A.V o) ∧
    G.energy (A.V o) ≤ (4 + 2 * (Fintype.card U : ℝ)) * A.B o := by
  rw [energy_eq hg]
  exact ⟨P.upper ho, P.lower ho⟩

theorem field_bound {L : ℝ} (hL : 4 + 2 * (Fintype.card U : ℝ) ≤ L)
    (o : Ω) (ho : o ∈ A.ν.support) : G.energy (A.V o) ≤ L * A.B o :=
  (P.comparison hg o ho).2.trans (mul_le_mul_of_nonneg_right hL (A.nonneg o ho))

theorem exposure {J : I → Type*} (S : ∀ i, A.Setting (J i)) {L K : ℝ}
    (hL : 4 + 2 * (Fintype.card U : ℝ) ≤ L)
    (hord : ∀ i, ∀ o ∈ A.ν.support,
      (S i).μ.mean (fun j => orderLoss (A.V o) ((S i).b o j)) ≤ L * A.B o)
    (hk : 1 ≤ K) (hd : (G.d : ℝ) + 1 ≤ K) (hc : G.C + 1 ≤ K)
    (hl : L ≤ K) (hK : 128 * K ^ 3 ≤ s.p 1) :
    A.Exposure s S G L :=
  ⟨(by positivity : 0 ≤ 4 + 2 * (Fintype.card U : ℝ)).trans hL, P.field_bound hg hL,
    hord, K, hk, hd, hc, hl, hK⟩

variable [DecidableEq Z] [DecidableEq U] [Fintype X]
  (x : X → ι → ℝ) (hη : s.p (-1) ≤ G.η) (hn : (Fintype.card X : ℝ) ≤ s.p 1)
  (hx : ∀ k i j, |x k i - x k j| ≤ s.p (-13760000) * G.metric i j)
include hη hn hx

theorem auxiliary (o : Ω) (ho : o ∈ A.ν.support) :
    A.integral z o + A.integral x o ≤ 2 * G.energy (A.V o) := by
  have hu := P.comparison hg o ho
  have hbase := (P.base_le ho).trans hu.1
  have ha : A.integral x o ≤ s.p (-12800000) * G.energy (A.V o) :=
    Auxiliary.at_visit s G hη (A.V o) x hn hx
  have hh := ha.trans (mul_le_of_le_one_left ((A.nonneg o ho).trans hu.1)
    ((s.mono (by decide)).trans_eq s.pzero))
  linarith only [hbase, hh]

theorem calibration (hκ : t.κ ≤ s.p (-1024)) (hU : 4 + 2 * (Fintype.card U : ℝ) ≤ s.p 1)
    (hM : ∀ o ∈ A.ν.support, A.M o ≤ s.p 65 * (A.T o + (A.integral z o + A.integral x o))) :
    A.Calibration s := by
  refine ⟨s.p 65, 2 * (4 + 2 * (Fintype.card U : ℝ)), fun o => A.integral z o + A.integral x o,
    s.nn _, le_rfl, control s hκ (by positivity) hU, ?_, hM⟩
  intro o ho
  rw [mul_assoc 2]
  exact (P.auxiliary hg x hη hn hx o ho).trans
    (mul_le_mul_of_nonneg_left (P.comparison hg o ho).2 zero_le_two)

end Profile
end Frame
end
end SFM.LiveProgress
