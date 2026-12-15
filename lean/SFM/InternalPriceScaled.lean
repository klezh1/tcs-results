module

public import SFM.InternalPriceLoss
public import SFM.RelativeGainRows

/-!
# Internal experiments with a larger exchange budget

The internal estimate permits an exchange scalar as large as the
inverse gap bound. This variant uses the current normalized row weights
and frozen registers directly, before the selection of a future test.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Slab SlabSlack LiveProgress PriceTransport Movement RelativeGain
open scoped Classical
noncomputable section

universe uk uv ui uz
variable {α ι σ β Ω W J : Type*} {K : Type uk}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {q : Scale ι}
  [Fintype K] [Fintype W] [DecidableEq W]
  {A : Frame D r q Ω} {s : Budget.Scale}

theorem larger_cap (H : Family D r q Ω J) (s : Budget.Scale)
    (hg : q.g₀⁻¹ ≤ s.p 32000705) (hw : q.w⁻¹ ≤ s.p 31999681)
    (hd : (D.depth : ℝ) ≤ s.p 1) (hR : H.R ≤ s.p 32000705) :
    priceCap H ≤ s.p 32001000 := by
  have h := mul_le_mul hd hw (inv_nonneg.mpr q.w_pos.le) (s.nn _)
  rw [s.mul] at h
  have ha := h.trans (s.mono (show (1 : ℤ) + 31999681 ≤ 32000705 by decide))
  unfold priceCap slabFactor
  rw [mul_assoc 2 (D.depth : ℝ) _]
  linarith only [hg, ha, hR, s.step_le (show (32000705 : ℤ) < 32001000 by decide), s.nn 32000705]

namespace RoutePlan

variable (P : RoutePlan A s K W)

def Payment (u : ℤ) := ∀ o ∈ A.ν.support, P.total o ≤ s.p u * A.B o

variable {u : ℤ}

theorem payment_scalar (hb : P.Payment u) (o : Ω) (ho : o ∈ A.ν.support) :
    P.total o / P.d o ≤ s.p (32000321 + u) * A.B o := by
  rw [div_le_iff₀ ((s.positive _).trans_le (P.floor o))]
  refine (hb o ho).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (P.floor o)
    (mul_nonneg (s.nn _) (A.nonneg o ho))))
  rw [mul_right_comm, s.mul, show 32000321 + u + -32000321 = u by omega]

def paid (hb : P.Payment u) : A.Setting (W → Bool) where
  μ := P.μ
  π := P.order
  b := P.prices
  orders o _ a _ := P.perm o a
  prices o _ a _ := P.lift o a
  R := s.p (32000321 + u)
  R_nonneg := s.nn _
  signed o ho := (P.tariff o).signed r (A.V o) (P.order o) (P.prices o)
    (fun j _ => P.perm o j) (fun j _ => P.lift o j) (fun j _ => P.routed o j)
    (P.payment_scalar hb o ho)

theorem paid_cap (hb : P.Payment u) (ha : A.Positive) (hu : u ≤ 384) :
    ((P.paid hb).family ha).R ≤ s.p 32000705 :=
  s.mono (show 32000321 + u ≤ 32000705 by omega)

variable {V : Type uv} {I : Type ui} {E : Type*} {Z : I → Type uz}
  [Fintype Ω] [Fintype V] [Fintype I] [∀ i, Fintype (Z i)]
  {π : Resample.Law Ω} {G : Ω → Prop} {X : V → Ω → Bool}
  {label : α → V} {R : Movement.Records Ω I Z} {n : ℕ} {b : ℝ}
  {T : Tests E} {e₀ e₁ : E}

theorem paid_tests (hb : P.Payment u) (ha : A.Positive)
    (C : Source ((P.paid hb).family ha) s π G X label R n)
    (B₀ : Emission (reference ((P.paid hb).family ha)))
    (B₁ : Emission (exchange ((P.paid hb).family ha) P.batches))
    (F₀ : Experiment C B₀ T b e₀) (F₁ : Experiment C B₁ T b e₁)
    (hp : 0 < b) :
    InternalTests.{_, _, _, _, _, _, _, uk, uz, uv, ui} s T ((P.paid hb).family ha) :=
  .run (V := V) (L := I) (K := K) (Z := Z) C B₀ P.batches B₁ F₀ F₁ hp P.route
    (fun o _ j _ => P.routed o j) (fun o _ => (P.tariff o).balance)
    (fun o ho k => ((P.tariff o).scalar k).trans (P.payment_scalar hb o ho))

end RoutePlan

variable {V : Type*} [Fintype V] [Fintype Ω]
  {π : Resample.Law Ω} {G : Ω → Prop} {X : V → Ω → Bool} {label : α → V}
  {W₀ : ℕ → Ω → ℝ} {E : ℕ → Ω → Prop} {n R t : ℕ}

theorem Source.of_rows (H : Family D r q Ω J)
    (A : Rows.Check s n R t π X W₀ E G label)
    (hν : H.ν = Channel.restrict π G (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) A.half))
    (hX : ∀ i o, o ∈ H.ν.support →
      Posterior.bit (H.V o).X i = flag (fun x => X (label i) x = true) o)
    (hedge : H.EdgeControl (s.p 32000) (s.p (-31680000)))
    (hcard : (Fintype.card α : ℝ) ≤ s.n)
    (hg : q.g₀⁻¹ ≤ s.p 32000705) (hw : q.w⁻¹ ≤ s.p 31999681)
    (hd : (D.depth : ℝ) ≤ s.p 1) (hR : H.R ≤ s.p 32000705) :
    Source H s π G X label (InformationCost.rowRecords X W₀ E s n R t) n where
  size := A.size
  card := hcard
  cap := larger_cap H s hg hw hd hR
  edges := hedge
  half := A.half
  rejected := A.limit
  retained := hν
  observed := hX
  cover i := A.conditional i (D.rep i)

end
end SFM.InternalPrice
