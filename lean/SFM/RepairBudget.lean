module

public import SFM.RepairInstall
public import SFM.RepairCuts
public import SFM.Budget
public import SFM.Movement

/-!
# Numerical payment for reset and support measurements

All widths and displacements are numbers of lattice sites. One mesh unit
is of order 1/(n ρ^12). Thus the sparse cutoff n^(-1/3) costs
n^(2/3) ρ^12 sites. The exponent of that quantity is rounded up once.
The polylogarithmic overhead includes the number of folds and trials,
the path length for individual prices, and the cost of a single pilot.
-/

@[expose] public section
namespace SFM.Repair
open Finset Budget Resample Movement
noncomputable section

/-- Counts from a single comparison with the installed version.
Large supports are reinstalled. Small supports use the windows. -/
structure Reset where
  moved : ℕ
  marks : ℕ
  jump : ℕ
  primary : ℕ
  sparse : ℕ
  large : ℕ
  factor : ℕ

/-- One administrative unit, the original cuts, tree and bin updates,
primary windows, sparse windows, and whole large supports. -/
def Reset.bill (u : Reset) (P : ℕ) : ℕ :=
  1 + u.moved * (u.jump + 1) +
    u.moved * (u.jump + 1) * P +
    u.marks * (u.jump + 5 * u.primary) * (P * u.factor ^ 2) +
    u.moved * (u.jump + 5 * u.sparse) * P +
    u.large * P

/-- k = n^.001, ρ = n^.000001. The primary width is bounded by
P A k^4 sqrt(n) ρ^12 with A of order ρ². The factor is the mesh
aspect ratio A. The sparse width allows every period up to n^(-1/3). -/
structure Fits (s : Scale) (P : ℕ) (u : Reset) : Prop where
  moved : (u.moved : ℝ) ≤ s.p 2944000
  marks : (u.marks : ℝ) ≤ s.p 2240000
  jump : (u.jump : ℝ) + 1 ≤ P * s.p 640384
  primary : (u.primary : ℝ) ≤ P * s.p 16128448
  sparse : (u.sparse : ℝ) ≤ P * s.p 21333718
  large : (u.large : ℝ) ≤ P * s.p 21333334
  factor : (u.factor : ℝ) ≤ P * s.p 64

variable {s : Scale} {P : ℕ} {u : Reset}

theorem sparse_rounding (s : Scale) :
    s.n ^ ((2 : ℝ) / 3 + 12 / 1000000) ≤ s.p 21333718 := by
  apply Real.rpow_le_rpow_of_exponent_le s.one_le
  norm_num

theorem primary_scale (s : Scale) :
    s.p 16128448 = s.n ^ ((1 : ℝ)/2 + 4 / 1000 + 14 / 1000000) := by
  unfold Scale.p
  congr 1
  norm_num

theorem step_of_small (s : Scale) (i : ℤ) (hi : 0 ≤ i) : 1 ≤ s.p i :=
  s.pzero.symm.le.trans (s.mono hi)

private theorem enlarged {D H : ℕ} {a b : ℤ}
    (hd : (D : ℝ) + 1 ≤ (P : ℝ) * s.p a)
    (hh : (H : ℝ) ≤ P * s.p b) (hle : a ≤ b) :
    (D : ℝ) + 5 * H ≤ 6 * P * s.p b := by
  have he := hd.trans (mul_le_mul_of_nonneg_left (s.mono hle) (Nat.cast_nonneg _))
  linarith only [he, hh]

private theorem rate_units {a b c d : ℤ} {x y z : ℕ} {p r : ℝ}
    (hx : (x : ℝ) ≤ s.p a) (hy : (y : ℝ) ≤ p * s.p b)
    (hz : (z : ℝ) ≤ r * s.p c) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hs : a + b + c ≤ d) :
    ((x * y * z : ℕ) : ℝ) ≤ p * r * s.p d := by
  rw [Nat.cast_mul, Nat.cast_mul]
  have h₁ := mul_le_mul hx hy (Nat.cast_nonneg _) (s.nn _)
  refine (mul_le_mul h₁ hz (Nat.cast_nonneg _) (mul_nonneg (s.nn _)
    (mul_nonneg hp (s.nn _)))).trans ?_
  rw [show s.p a * (p * s.p b) * (r * s.p c) =
    p * r * (s.p a * s.p b * s.p c) by ring, s.mul, s.mul]
  exact mul_le_mul_of_nonneg_left (s.mono hs) (mul_nonneg hp hr)

/-- The full local reset, before taking expectations over the schedule. -/
theorem reset_price (hp : 1 ≤ P) (hover : 64 * (P : ℝ)^4 ≤ s.p 1)
    (h : Fits s P u) : (u.bill P : ℝ) ≤ s.p 1 * s.p 24277718 := by
  have hn : 1 ≤ (P : ℝ) := by exact_mod_cast hp
  have hn₀ : 0 ≤ (P : ℝ) := Nat.cast_nonneg _
  have h₁ : (P : ℝ) ≤ P^4 := le_self_pow₀ hn (by decide)
  have h₂ : (P : ℝ)^2 ≤ P^4 := pow_le_pow_right₀ hn (by decide)
  have ho := step_of_small s 24277718 (by decide)
  have hP : (P : ℝ) ≤ P * s.p 0 := by rw [s.pzero, mul_one]
  have htree := rate_units (d := 24277718) h.moved
    (show ((u.jump + 1 : ℕ) : ℝ) ≤ P * s.p 640384 by simpa using h.jump)
    hP hn₀ hn₀ (by decide)
  have hprice : ((u.moved * (u.jump + 1) : ℕ) : ℝ) ≤
      ((u.moved * (u.jump + 1) * P : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hp)
  have ha : ((u.jump + 5 * u.primary : ℕ) : ℝ) ≤ 6 * P * s.p 16128448 := by
    push_cast
    exact enlarged h.jump h.primary (by decide)
  have hb : ((u.jump + 5 * u.sparse : ℕ) : ℝ) ≤ 6 * P * s.p 21333718 := by
    push_cast
    exact enlarged h.jump h.sparse (by decide)
  have hf : ((P * u.factor^2 : ℕ) : ℝ) ≤ (P : ℝ)^3 * s.p 128 := by
    rw [Nat.cast_mul, Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h.factor 2) hn₀).trans_eq ?_
    rw [mul_pow, sq (s.p 64), s.mul, show (64:ℤ) + 64 = 128 by decide]
    ring
  have hbase := rate_units (d := 24277718) h.marks ha hf (by positivity) (by positivity)
    (by decide)
  have hsparse := rate_units (d := 24277718) h.moved hb hP (by positivity) hn₀ (by decide)
  have hbig : ((u.large * P : ℕ) : ℝ) ≤ (P : ℝ)^2 * s.p 24277718 := by
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_right
      (h.large.trans (mul_le_mul_of_nonneg_left (s.mono (show (21333334:ℤ) ≤ 24277718
        by decide)) hn₀)) hn₀).trans_eq ?_
    ring
  have h4 := mul_le_mul_of_nonneg_right (hn.trans h₁) (s.nn 24277718)
  have h24 := mul_le_mul_of_nonneg_right h₂ (s.nn 24277718)
  have hmax := mul_le_mul_of_nonneg_right hover (s.nn 24277718)
  rw [Reset.bill]
  simp only [Nat.cast_add, Nat.cast_one] at htree hbase hsparse hbig hprice ⊢
  linarith only [hprice, htree, hbase, hsparse, hbig, ho, h4, h24, hmax]

/-- Each low-support insertion pays a path per supported position
and per plain-grid boundary, with at most two windows per member. -/
theorem support_price {K M L q : ℕ}
    (hover : (2 : ℝ) * (M + 1) * (L + 1) * q ≤ s.p 1) :
    ((q * (2 * K * (M + 1) * (L + 1)) : ℕ) : ℝ) ≤ s.p 1 * K := by
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hover (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

variable {Ω : Type*} [Fintype Ω] (μ : Resample.Law Ω)

/-- Any collection of completed reset batches, including the overshoot. -/
theorem charge_resets (hp : 1 ≤ P) (hover : 64 * (P : ℝ)^4 ≤ s.p 1)
    (l : Ω → List Reset) (hf : ∀ a, 0 < μ.p a → ∀ v ∈ l a, Fits s P v)
    (hn : avg μ (fun a => ((l a).length : ℝ)) ≤ s.p 34624000) :
    avg μ (fun a => (((l a).map (fun v => v.bill P)).sum : ℝ)) ≤
      s.p 1 * s.p 34624000 * s.p 24277718 := by
  have h₀ (a : Ω) (ha : 0 < μ.p a) :
      (((l a).map (fun v => v.bill P)).sum : ℝ) ≤
        (s.p 1 * s.p 24277718) * ((l a).length : ℝ) := by
    have hh := hf a ha
    generalize l a = xs at hh ⊢
    induction xs with
    | nil => simp
    | cons v vs ih =>
      have hv := reset_price hp hover (hh v List.mem_cons_self)
      have htail := ih (fun w hw => hh w (List.mem_cons_of_mem _ hw))
      simp only [List.map_cons, List.sum_cons, List.length_cons,
        Nat.cast_succ, mul_add, mul_one]
      linarith only [hv, htail]
  refine (avg_mono μ h₀).trans ?_
  rw [avg_scale, mul_right_comm (s.p 1) (s.p 34624000)]
  exact mul_le_mul_of_nonneg_left hn (mul_nonneg (s.nn _) (s.nn _))

theorem charge_insertions (installed cost : Ω → ℝ)
    (hi : avg μ installed ≤ s.p 63776000)
    (hpath : ∀ a, 0 < μ.p a → cost a ≤ s.p 1 * installed a) :
    avg μ cost ≤ s.p 1 * s.p 63776000 := by
  refine (avg_mono μ hpath).trans ?_
  rw [avg_scale]
  exact mul_le_mul_of_nonneg_left hi (s.nn _)

end
end SFM.Repair
