module

public import SFM.PriceTransportSimultaneous
public import SFM.PriceTransportPhase

/-!
# Size of the phase electorates

All finite phase choices in the transport pilots and the absolute
mesh have a priori support bounds independent of the metric, public
ordering, prices and scalar shifts.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset SlabSlack
open scoped Classical
noncomputable section

namespace Bins
variable {J T : Type*} [Fintype J] [Fintype T]

theorem support (y : J → T → ℝ) (B : ℕ) :
    (lottery y B).support.card ≤ Fintype.card T * (Fintype.card J * B) + 2 := by
  refine (card_filter_le (breaks y B) _).trans ?_
  unfold breaks
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  rw [Nat.mul_left_comm, ← card_univ]
  refine card_biUnion_le_card_mul _ _ _ fun a _ => ?_
  rw [← card_univ]
  refine card_biUnion_le_card_mul _ _ _ fun i _ => ?_
  exact card_image_le.trans_eq (card_range _)

end Bins

theorem Board.lottery_bound {T : Type*} [Fintype T] {D : T → T → ℝ} {L : ℕ}
    (g : Fields T D L) :
    g.lottery.support.card ≤ Fintype.card T * passes (Fintype.card T) L + 2 := by
  rw [← field_count]
  exact Bins.support g.y _

namespace Mesh
open Bins
variable {ι A : Type*} [Fintype ι] [Fintype A]
    {D : ι → ι → ℝ} {ρ : ι → ℝ} {s : A → ι → ℝ} {C L : ℝ}

/-- Before equal breakpoints coalesce, each label and each public
score contributes at most twice the scale denominator per mesh. -/
def phases_bound (m a N : ℕ) := (N+1) * (a*m) * (2*2^N) + 2

theorem Geometry.small_phases (h : Geometry D ρ s C L) (N : ℕ) :
    ∃ μ, Phases μ s N ∧ μ.support.card ≤ phases_bound (Fintype.card ι) (Fintype.card A) N := by
  let J := Fin (N+1) × A × ι
  let y (v : J) := normScore (s v.2.1) v.2.2
  let K (v : J) := 2 ^ v.1.val
  let cuts (v : J) := (range (2*K v)).image (fun j => clip (y v - boundary (K v) j))
  let R := insert (0 : ℝ) (insert 1 (univ.biUnion cuts))
  have ha : 0 ∈ R := by simp [R]
  have hb : 1 ∈ R := by simp [R]
  refine ⟨Bins.phases R ha hb, ⟨fun _ ht => phase_range ht, ?_⟩, ?_⟩
  · intro n hn a i
    apply exact_of_points ha hb (by positivity) (norm_bound (h.bound _ _))
    intro j hj
    exact mem_insert_of_mem (mem_insert_of_mem
      (mem_biUnion.mpr ⟨(⟨n,Nat.lt_succ_of_le hn⟩,a,i), mem_univ _,
        mem_image_of_mem _ (mem_range.mpr hj)⟩))
  · refine (card_filter_le R _).trans ?_
    unfold R phases_bound
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    rw [show (N+1) * (Fintype.card A * Fintype.card ι) = (univ : Finset J).card by
      simp [J]]
    refine card_biUnion_le_card_mul _ _ _ fun v _ => ?_
    refine card_image_le.trans ((card_range _).trans_le ?_)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_lt_succ v.1.isLt))

end Mesh
end
end SFM.PriceTransport

namespace SFM.PriceTransport.Choice
open Finset SlabSlack
open scoped Classical
noncomputable section

variable {J : Type} (μ : SlabSlack.Law J)

def denominator := ∑ j ∈ μ.support, tokens μ j

theorem denominator_eq : (denominator μ : ℝ) = total μ := by
  simp [denominator,total]

theorem denominator_range :
    μ.support.card ≤ denominator μ ∧ denominator μ ≤ 2 * μ.support.card := by
  constructor
  · exact_mod_cast (large μ).trans_eq (denominator_eq μ).symm
  · have h : total μ ≤ 2 * μ.support.card := by
      calc
        _ ≤ ∑ j ∈ μ.support, 2 * μ.support.card * μ.prob j := by
          refine sum_le_sum fun j hj => Nat.floor_le ?_
          exact mul_nonneg (by positivity) (μ.nonneg j hj)
        _ = _ := by rw [← mul_sum, μ.mass, mul_one]
    exact_mod_cast (denominator_eq μ).trans_le h

theorem tokens_le {j : J} (hj : j ∈ μ.support) : tokens μ j ≤ denominator μ :=
  single_le_sum (fun _ _ => Nat.zero_le _) hj

theorem probability_code {n : ℕ} (hn : μ.support.card ≤ n) (j : J)
    (hj : j ∈ μ.support) :
    ∃ a b : Fin (2*n+1), 0 < b.val ∧ a ≤ b ∧
      (rounded μ).prob j = (a.val : ℝ) / b.val := by
  have hu := (denominator_range μ).2.trans (Nat.mul_le_mul_left _ hn)
  refine ⟨⟨_,Nat.lt_succ_of_le ((tokens_le μ hj).trans hu)⟩,
    ⟨_,Nat.lt_succ_of_le hu⟩, (support_pos μ).trans_le (denominator_range μ).1,
    tokens_le μ hj, ?_⟩
  simp only [rounded,denominator_eq]

end
end SFM.PriceTransport.Choice
