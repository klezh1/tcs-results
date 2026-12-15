module

public import SFM.BaseFieldContactPower
import Mathlib.Tactic.Positivity

/-!
# Physical separation and tile diameter for a primary probe

An offer carries a real disagreement pair. We choose the dyadic
separation for the two masks, then use the pressure on the nearby
witness pair to control every leader in the enlarged mathematical cell.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (A : Frame P.layout r (scale P k) Ω)
  (w : Window V d) (Z : R.offerAt P A w)

abbrev leftAt := Plus P.layout.q (pull R.bank (plateau d) (lift P) w.1) Z.y
abbrev rightAt := Minus P.layout.q (pull R.bank (plateau d) (lift P) w.1) Z.y

structure Contact (j : ContactIndex n) (a : ℝ) : Prop where
  lower : s.p (-32000065) ≤ contactScale j
  upper : contactScale j ≤ 1
  lo : s.p (-16000256) ≤ a
  hi : a ≤ s.p (-15872000)
  price : FilterMesh.width w.1 ≤ contactFactor d * s.p 64 * BaseField.price s a (contactScale j)
  across : ∀ i ∈ R.leftAt P A w Z, ∀ l ∈ R.rightAt P A w Z,
    contactScale j ≤ A.distance (P.leader i) (P.leader l)
  near : ∀ i, inside (FilterMesh.width w.1) w.2 (P.layout.q i) → a ≤ 2 * coeff H (P.mark i)
  witness : ∃ i ∈ R.leftAt P A w Z, a = coeff H (P.mark i)

theorem contact (hs : Strong H) (hr : P.OnRows A) :
    ∃ j a, R.Contact P A w Z j a := by
  let L := R.leftAt P A w Z
  let U := R.rightAt P A w Z
  have hp : L.Nonempty ∧ U.Nonempty :=
    R.field_sides P A (fun _ : Unit => w) (fun _ => Z) ()
  have hb : ∀ i ∈ L, ∀ l ∈ U,
      s.p (-32000064) ≤ H.now.raw (P.mark i) (P.mark l) ∧ H.now.raw (P.mark i) (P.mark l) ≤ 1 := by
    intro i hi l hl
    have hn : i ≠ l := by
      rintro rfl
      exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hl).1
    exact ⟨H.lower _ _ (P.distinct hn),H.now.raw_le _ _⟩
  obtain ⟨j,hj,ha,i,hi,l,hl,hd⟩ :=
    contact_power R.size hp.1 hp.2 (fun i l => H.now.raw (P.mark i) (P.mark l)) hb
  obtain ⟨hq,hg⟩ := R.field_pair P A (fun _ : Unit => w) (fun _ => Z) () hi hl
  have hc := field_contact hs R.room (width_floor R.tick w.1) hq hg hd ((s.nn _).trans hj)
  refine ⟨j,coeff H (P.mark i),hj,contactScale_le _,H.coeff.lo _,H.coeff.hi _,hc,
    ?_,?_,i,hi,rfl⟩
  · intro x hx y hy
    rw [Reset.distance P hr]
    exact ha x hx y hy
  · intro x hx
    have ht : coeff H (P.mark i) ≤ s.p (-15872000) := H.coeff.hi _
    have hw := width_bound R.room ht ((s.nn _).trans hj) (contactScale_le _) hc
    have hin := R.field_inside P A (fun _ : Unit => w) (fun _ => Z) () (Or.inl hi)
    exact near_leader hs hw hin hx

variable {R P A w Z} {j : ContactIndex n} {a : ℝ} (C : R.Contact P A w Z j a)
include C

theorem Contact.tile (hr : P.OnRows A) {B G : ℝ}
    (hg : 0 < G) (hB : 16384 * contactFactor d * s.p 64 * B ≤ G)
    {i l : P.Index} (hi : inside (FilterMesh.width w.1) w.2 (P.layout.q i))
    (hd : H.G.base (P.mark i) (P.mark l) ≤ B * FilterMesh.width w.1 / G) :
    A.distance (P.leader i) (P.leader l) ≤ contactScale j / 4096 := by
  have hL := mul_nonneg (contactFactor_pos d).le (s.nn 64)
  have hh := FilterMesh.width_pos w.1
  have ht := (s.positive _).trans_le C.lower
  have hdiam :
      2 * (contactFactor d * s.p 64) * 2 * H.G.base (P.mark i) (P.mark l) ≤
        FilterMesh.width w.1 * (1/4096) := by
    apply le_trans (mul_le_mul_of_nonneg_left hd
      (mul_nonneg (mul_nonneg zero_le_two hL) zero_le_two))
    rw [← mul_div_assoc,div_le_iff₀ hg]
    linarith only [mul_le_mul_of_nonneg_right hB hh.le]
  rw [Reset.distance P hr,show contactScale j / 4096 = (1/4096) * contactScale j by ring]
  exact inside_tile s ((s.nn _).trans C.lo) (C.near i hi) ht
    (H.now.raw_nn (P.mark i) (P.mark l)) hL hh C.price
    (bound_below H (P.mark i) (P.mark l)) hdiam (by norm_num)

end
end SFM.LiveProgress.Reset.Design

