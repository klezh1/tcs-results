module

public import SFM.RepairDyadic
public import SFM.SlabLocalBirthScale

/-!
# A visit using the actual birth line

These are the geometric and numerical prerequisites of the physical
batches, at the specific widths of the slab construction. They allow
the first live center to have already exposed some labels. The mark
cap and the dyadic mesh suffice uniformly at every later reset.
-/

@[expose] public section
namespace SFM.Repair.Visit

open Finset Budget CenterUpdate SFM.Repair.Dyadic SlabLocal.Birth
open scoped Classical
noncomputable section

variable {α K ι : Type*} [Fintype α] (s : Scale) (x : α → ℝ)
  (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) {d P H S L A T : ℕ}
  {Z Z' : Finset α} {c c' : α → ℝ} {rep rep' : α → α} {extra extra' : α → K}

def geometry (d : ℕ) (Z : Finset α) (c : α → ℝ) (rep : α → α) (extra : α → K) :=
  angular (scaled s x hx).intervals Z (s.p (-31360000)) c rep (index d) extra

def moved (Z : Finset α) := (scaled s x hx).intervals.exposed Z (s.p (-31360000))

def settings (Z : Finset α) (H S L A : ℕ) : Reset :=
  ⟨(moved s x hx Z).card, Z.card, jumpCap s, H, S, L, A⟩

theorem exposed (hz : (Z.card : ℝ) ≤ s.p 2240000) :
    ((moved s x hx Z).card : ℝ) ≤ s.p 2944000 :=
  (scaled s x hx).intervals.exposure_scaled s (s.mono (by decide)) (s.mono (by decide))
    (slab_size s x hx) hz

theorem sites (hd : Good s d) (hn : (Fintype.card α : ℝ) ≤ s.n+2)
    (h : Positions x Z (s.p (-31360000)) c) (hz : (Z.card : ℝ) ≤ s.p 2240000)
    (rep : α → α) (extra : α → K) :
    ((univ.image (geometry s x hx d Z c rep extra).pos).card : ℝ) ≤ 863 * s.p 31999680 := by
  have hs := angular_sites (scaled s x hx).intervals (unit_pos d) 0 h hx
    (s.mono (by decide)) (s.mono (by decide)) (slab_size s x hx) hz rep (index d) extra
  refine hs.trans ?_
  have ho := occupancy s x hx hd hn (s.p (-31360000))
  refine (add_le_add ho (s.mono (show (2944000:ℤ) ≤ 31999680 by decide))).trans_eq ?_
  ring

theorem initial_fit (hd : Good s d) (hn : (Fintype.card α : ℝ) ≤ s.n+2)
    (h : Positions x Z (s.p (-31360000)) c) (hz : (Z.card : ℝ) ≤ s.p 2240000)
    (rep : α → α) (extra : α → K) (hp : 863 ≤ P)
    (ht : (T : ℝ) ≤ P * s.p 31999936) (hf : (A : ℝ) ≤ P * s.p 64)
    (hl : (L : ℝ) ≤ P * s.p 1920000) :
    BirthFits s (univ.image (geometry s x hx d Z c rep extra).pos).card T A L P :=
  ⟨(sites s x hx hd hn h hz rep extra).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (s.nn _)), ht, hf, hl⟩

theorem reset_fit (hd : Good s d) (hz : (Z.card : ℝ) ≤ s.p 2240000)
    (hp : 8194 ≤ P) {C : ℝ} (hc : 128 * C ≤ P)
    (hb : (H : ℝ) * unit d ≤ C * s.p (-15871936))
    (hr : (S : ℝ) * unit d ≤ s.n ^ ((-1:ℝ)/3))
    (hl : (L : ℝ) ≤ P * s.p 21333334)
    (hf : (A : ℝ) ≤ P * s.p 64) :
    Fits s P (settings s x hx Z H S L A) :=
  physical_fits hp (hd.subdivisions (b := 0) (by decide)) (exposed s x hx hz) hz
    rfl hc hb hr hl hf

theorem motion (hd : Good s d) (hZ : Z ⊆ Z')
    (h : Positions x Z (s.p (-31360000)) c) (h' : Positions x Z' (s.p (-31360000)) c')
    (hr : ∀ i ∉ Z, rep i = i) (hr' : ∀ i ∉ Z', rep' i = i)
    (he : ∀ i ∉ moved s x hx Z', extra i = extra' i) (H S L A : ℕ) :
    ∃ a b, Program.Motion (settings s x hx Z' H S L A)
      (geometry s x hx d Z c rep extra) (geometry s x hx d Z' c' rep' extra')
      (moved s x hx Z') Z' a b :=
  angular_motion (scaled s x hx).intervals (unit_pos d)
    (hd.subdivisions (b := 0) (by decide)) (s.mono (by decide)) hZ h h' hr hr'
    (o := 0) (fun y hy _ => point_close d y hy)
    ((hd.range.2).trans (s.mono (by decide))) he

theorem high_support {r : ℝ} {N : ℕ}
    (hr : s.p (-960000) ≤ r) (hn : (N : ℝ) * r^2 ≤ 1) :
    (N : ℝ) ≤ s.p 1920000 := by
  have hu := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (s.nn _) hr 2) (Nat.cast_nonneg N)).trans hn
  rw [sq, s.mul] at hu
  have hh := mul_le_mul_of_nonneg_right hu (s.nn 1920000)
  rw [mul_assoc, s.mul, show (-960000 : ℤ) + -960000 + 1920000 = 0 by decide,
    s.pzero, mul_one, one_mul] at hh
  exact hh

theorem high_family (I : Finset ι) (r : ι → ℝ) (N : ι → ℕ)
    (hi : I.card ≤ P) (hr : ∀ i ∈ I, s.p (-960000) ≤ r i)
    (hc : ∀ i ∈ I, (N i : ℝ) * (r i)^2 ≤ 1) :
    ((∑ i ∈ I, N i : ℕ) : ℝ) ≤ P * s.p 1920000 := by
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun i h => high_support s (hr i h) (hc i h))).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (s.nn _)

end
end SFM.Repair.Visit
