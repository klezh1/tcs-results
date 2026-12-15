module

public import SFM.LiveProgressPlans
public import SFM.LiveProgressReset
public import SFM.LiveProgressCatalog
public import SFM.LiveProgress

/-!
# The measured profile at one retained posterior

The same cap, exchange charges and fields enter the scale of the
experiments and the estimates used for progress. The auxiliary widths
are removed by the Lipschitz comparison. No observations of these
widths are used by the procedure.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab SlabSlack
noncomputable section

variable {s : Budget.Scale}

theorem cap_rate {P B N L m K : ℝ} (hk : 1 ≤ K) (hK : 128 * K ^ 5 ≤ s.p 1)
    (hp : 0 ≤ P) (hb : 0 ≤ B) (hl : 0 ≤ L) (hm : 0 ≤ m)
    (hu : N + 1 ≤ K) (hp' : P ≤ K) (hb' : B ≤ K) (hl' : L ≤ K * s.p 64)
    (hm' : m ≤ K) {a b : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ b) :
    16 * (N+1) * P * B * ((2*m*L+1)*a + 3*b) ≤ s.p 65 * (a+b) := by
  have hk' := zero_le_one.trans hk
  have hk2 : 1 ≤ K^2 := one_le_pow₀ hk
  have hv : 1 ≤ K^2 * s.p 64 :=
    one_le_mul_of_one_le_of_one_le hk2 (s.pzero.ge.trans (s.mono (by decide)))
  have hw : 2*m*L+1 ≤ 3*K^2*s.p 64 := by
    have h := mul_le_mul hm' hl' hl hk'
    linarith only [h, hv]
  have h₁ : 16 * (N+1) * P * B ≤ 16 * K^3 := by
    calc
      _ ≤ 16 * K * K * K :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) hp' hp
          (by positivity)) hb' hb (by positivity)
      _ = _ := by ring
  have h₂ := add_le_add (mul_le_mul_of_nonneg_right hw ha)
    (mul_le_mul_of_nonneg_right (show 3 ≤ 3*K^2*s.p 64 by linarith only [hv]) ha')
  calc
    _ ≤ 16*K^3 * (3*K^2*s.p 64*a + 3*K^2*s.p 64*b) :=
      mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ = 48*K^5 * s.p 64 * (a+b) := by ring
    _ ≤ s.p 1 * s.p 64 * (a+b) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
        (by norm_num : (48 : ℝ) ≤ 128) (pow_nonneg hk' 5)).trans hK) (s.nn _))
      (add_nonneg ha ha')
    _ = _ := by rw [s.mul]; rfl

namespace Frame
variable {α ι σ β Ω E : Type*} {Z X U I : Type} {J : I → Type}
  {H : U → Type} {W : ∀ i, H i → Type}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι} {A : Frame D r t Ω}
  [Fintype Z] [Nonempty Z] [Fintype U] [Fintype I] [Fintype X]
  [DecidableEq Z] [DecidableEq U] [∀ i, Fintype (H i)]
  [∀ i j, Fintype (W i j)] [∀ i j, DecidableEq (W i j)]
  {z : Z → ι → ℝ} {v : U → ι → ℝ}
  {B : ∀ i j, A.Windows (W i j)} {height : ∀ i, H i → ℝ}
  {b : ∀ i j, W i j → Ω → ℝ} {h : A.Positive} {T : Tests E}

structure PilotCap (s : Budget.Scale) (A : Frame D r t Ω) (w : X → ι → ℝ) : Prop where
  estimate : ∃ P B N L K : ℝ, 1 ≤ K ∧ 128 * K ^ 5 ≤ s.p 1 ∧
    0 ≤ P ∧ 0 ≤ B ∧ 0 ≤ L ∧ N + 1 ≤ K ∧ P ≤ K ∧ B ≤ K ∧
    L ≤ K * s.p 64 ∧ (Fintype.card (Option (Bool × X)) : ℝ) ≤ K ∧
    ∀ o ∈ A.ν.support, A.M o ≤ 16 * (N+1) * P * B *
      ((2 * Fintype.card (Option (Bool × X)) * L + 1) * A.T o + 3 * A.integral w o)

theorem PilotCap.bound {w : X → ι → ℝ} (m : A.PilotCap s w) (o : Ω)
    (ho : o ∈ A.ν.support) : A.M o ≤ s.p 65 * (A.T o + A.integral w o) := by
  obtain ⟨P,B,N,L,K,hk,hK,hp,hb,hl,hu,hp',hb',hl',hm',he⟩ := m.estimate
  exact (he o ho).trans (cap_rate hk hK hp hb hl (Nat.cast_nonneg _) hu hp' hb' hl'
    hm' (A.T_nn o) (A.integral_nn w o))

theorem Profile.history (P : A.Profile z v B height b)
    (S : ∀ i, A.Setting (J i)) (G : Geometry D t A.p (Z ⊕ U))
    (hg : G.fields = Sum.elim z v)
    (cost : ∀ i j, t.cost i j ≤ G.cost i j) (x : X → ι → ℝ)
    (hx : ∀ k i j, |x k i - x k j| ≤ s.p (-13760000) * G.metric i j)
    (hn : (Fintype.card X : ℝ) ≤ s.p 1) (hη : s.p (-1) ≤ G.η)
    (hκ : t.κ ≤ s.p (-1024)) (hm : A.PilotCap s (Sum.elim z x))
    (sizes : A.Sizes s G) {L K : ℝ} (hL : 4 + 2 * (Fintype.card U : ℝ) ≤ L)
    (hord : ∀ i, ∀ o ∈ A.ν.support,
      (S i).μ.mean (fun j => orderLoss (A.V o) ((S i).b o j)) ≤ L * A.B o)
    (hk : 1 ≤ K) (hd : (G.d : ℝ) + 1 ≤ K) (hc : G.C + 1 ≤ K)
    (hl : L ≤ K) (hK : 128 * K ^ 3 ≤ s.p 1)
    (reference : A.reference.PriceTests s T h) (prices : ∀ i, (S i).PriceTests s T h)
    (slabs : A.SlabTest s T) (primary : A.Primary s T h S (A.integral z))
    (coef : ∀ i, H i → ℝ) (hc' : (∑ i, ∑ j, coef i j) ≤ s.p 1)
    (trials : ∀ i j, (B i j).SparseTest s T h S (height i j) (coef i j)) :
    A.Data s T h := by
  have hsmall : K ≤ s.p 1 := by
    have hk' : K ≤ K ^ 3 := by
      rw [pow_succ]
      exact le_mul_of_one_le_left (zero_le_one.trans hk) (one_le_pow₀ hk)
    linarith only [hk', hK, hk]
  refine .history S G (A.integral z) L cost ?_ sizes
    (P.exposure hg S hL hord hk hd hc hl hK) reference prices slabs primary
    (P.sparse_part coef hc' trials)
  refine P.calibration hg x hη hn hx hκ (hL.trans (hl.trans hsmall)) ?_
  intro o ho
  have he := hm.bound o ho
  rw [A.split_integral] at he
  exact he

end Frame
end
end SFM.LiveProgress
