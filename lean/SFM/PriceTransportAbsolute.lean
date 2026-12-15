module

public import SFM.PriceTransportRevenue
public import SFM.PriceTransportPhase

/-!
# Transport sampling of an absolute price

The assumptions below concern the scalar mark laws within each mesh.
This layer gives a single signed two-vertex draw, a paid affine cap,
a bias bound relative to that cap and a pointwise lower bound on the
cap by the dual transport value. These apply even to a zero price.
-/

@[expose] public section
namespace SFM.PriceTransport.Mesh
open Finset Slab SlabSlack MeasuredSample Transport
open scoped Classical
noncomputable section

variable {ι α β A : Type}

theorem scale_anti : Antitone scale := by
  refine antitone_nat_of_succ_le fun n => ?_
  linarith only [twice n, scale_pos (n+1)]

variable {N B : ℕ}

def radius (B : ℕ) (n : Fin (N+1)) : ℚ := B * (4 / (2^n.val : ℕ))

theorem radius_eq (B : ℕ) (n : Fin (N+1)) : (radius B n : ℝ) = B * scale n.val := by
  simp [radius,scale]

theorem radius_pos (hB : 0 < B) (n : Fin (N+1)) : 0 < radius B n := by
  unfold radius
  positivity

variable [Fintype ι] [LinearOrder β] (e : ι ↪ β)
    {D : ι → ι → ℝ} {ρ : ι → ℝ} {s : A → ι → ℝ} {t : ℝ}
    {C L : ℝ}

def parents (e : ι ↪ β) (ρ : ι → ℝ) (s : A → ι → ℝ) (t : ℝ)
    (n : Fin (N+1)) := stage e ρ s t n

def absolute (e : ι ↪ β) (ρ : ι → ℝ) (s : A → ι → ℝ) (t : ℝ)
    (M : Fin (N+1) → Table α → ℝ) (v : Fin (N+1) → Goal α (Bucket.Mark ι)) (B : ℕ) :=
  Route.draw (parents e ρ s t) M v (radius B)

def charge (M : Fin (N+1) → Table α → ℝ) (B : ℕ) (f : Table α) :=
  2 * Route.cost M (radius B) f

variable {M : Fin (N+1) → Table α → ℝ} {v : Fin (N+1) → Goal α (Bucket.Mark ι)}
    {f : Table α} {h : History α} {q : ℕ}

theorem charge_eq : charge M B f =
    2 * B * ∑ n : Fin (N+1), scale n * M n f := by
  rw [charge,Route.cost_eq,mul_sum,mul_sum]
  exact sum_congr rfl fun n _ => by rw [radius_eq]; ring

theorem charge_nn (hm : ∀ n, 0 ≤ M n f) : 0 ≤ charge M B f := by
  rw [charge_eq]
  exact mul_nonneg (by positivity) (sum_nonneg fun n _ => mul_nonneg (scale_pos _).le (hm n))

theorem measured_charge [Fintype α] (hm : ∀ n, Measured h (M n)) :
    Measured h (charge M B) := by
  unfold charge
  simpa only [Rat.cast_ofNat] using
    (Route.measured (R := radius B) hm).scale 2

theorem compile [Fintype α] [DecidableEq α] (hB : 0 < B)
    (hm : ∀ n, Measured h (M n)) (hn : ∀ f, IsSubmodular f → ∀ n, 0 ≤ M n f)
    (hv : ∀ n, Compiles h q (discrete α (Bucket.Mark ι)) (v n)) :
    Compiles h q (reader α (Option ι)) (absolute e ρ s t M v B).payoff :=
  Route.compile (radius_pos hB) hm hn hv

theorem zero (hz : charge M B f = 0)
    (k : Fin (absolute e ρ s t M v B).n) :
    (absolute e ρ s t M v B).coeff f k = 0 :=
  Route.zero ((mul_eq_zero.mp hz).resolve_left two_ne_zero) k

variable (hg : Geometry D ρ s C L) (ht : t ≤ 1) (hB : 2*C+2 ≤ B)
    (hm : ∀ n, 0 ≤ M n f) (hv : ∀ n, Realized (v n) f)

omit [Fintype ι] in
include hg hB in
theorem Geometry.positive : 0 < B := by
  exact_mod_cast show (0 : ℝ) < B by linarith only [hg.sep_nn,hB]

include hg ht hB hm hv

theorem Geometry.bounded (k : Fin (absolute e ρ s t M v B).n) :
    let d := absolute e ρ s t M v B
    |d.coeff f k| * Travel.cost D ρ (d.left f k) (d.right f k) ≤
      Route.cost M (radius B) f := by
  refine Route.bound (p := parents e ρ s t) (radius_pos (hg.positive hB)) hm hv _ ?_ k
  intro n i
  rw [radius_eq]
  exact (hg.edge ht e n i).trans (mul_le_mul_of_nonneg_right hB (scale_pos _).le)

variable [DecidableEq ι] (hf : Fine D ρ C N) {g : ι → ℝ} {ε δ : ℝ}
    (hε : ε ≤ δ * ((B : ℝ) * scale N)) (hδ : 0 ≤ δ)
    (he : ∀ n : Fin (N+1), (∑ i, |Travel.group (rep e ρ s n t) g i -
      v n f (Bucket.value (M n f) i)|) ≤ ε * M n f)

include hf hε hδ he

theorem Geometry.accurate :
    ∑ x, |balanced g x - (absolute e ρ s t M v B).mean f x| ≤
      δ * charge M B f := by
  have hs (x : Option ι) :
      (∑ n : Fin (N+1), Travel.edge (parents e ρ s t n)
        (Travel.group (rep e ρ s n t) g) x) = balanced g x :=
    (Fin.sum_univ_eq_sum_range
      (fun n => Travel.edge (stage e ρ s t n) (Travel.group (rep e ρ s n t) g) x)
      (N+1)).trans (hg.telescope ht e hf g x)
  unfold absolute
  simp_rw [← hs, Route.mean (radius_pos (hg.positive hB)) hm hv, ← sum_sub_distrib]
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm, charge_eq, mul_sum, mul_sum]
  refine sum_le_sum fun n _ => (Travel.error _ _ _).trans ?_
  have hle : ε ≤ δ * ((B : ℝ) * scale n) :=
    hε.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (scale_anti (Nat.le_of_lt_succ n.isLt)) (Nat.cast_nonneg _)) hδ)
  calc
    _ ≤ 2 * (ε * M n f) := mul_le_mul_of_nonneg_left (he n) zero_le_two
    _ ≤ 2 * (δ * (B * scale n) * M n f) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (hm n)) zero_le_two
    _ = _ := by ring

theorem Geometry.pays (hsmall : δ ≤ 1/8) :
    W (Travel.cost D ρ) (balanced g) ≤ charge M B f := by
  have ha := hg.accurate e ht hB hm hv hf hε hδ he
  have hn := charge_nn (B := B) hm
  have hc : ∑ x, |balanced g x - (absolute e ρ s t M v B).mean f x| ≤
      Route.cost M (radius B) f / 4 := by
    refine ha.trans ((mul_le_mul_of_nonneg_right hsmall hn).trans_eq ?_)
    unfold charge
    ring
  exact PairDraw.pays_twice (Route.valid (radius_pos (hg.positive hB)) hm hv)
    (hg.bounded e ht hB hm hv) (Travel.cost_nonneg hg.nonneg (fun i => (hg.radii i).1))
    (balanced_total g) (a := none)
    (fun i => by cases i with
      | none => exact (by norm_num : (0 : ℝ) ≤ 4)
      | some i => exact (hg.radii i).2) hc

end
end SFM.PriceTransport.Mesh
