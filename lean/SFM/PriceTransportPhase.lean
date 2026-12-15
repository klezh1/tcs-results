module

public import SFM.PriceTransportScores

/-!
# A finite phase law for all price meshes

The chance of changing the representative of two given labels is
bounded by the sum of their expected key differences. The common
shift makes each expected absolute difference exactly a scaled score
difference. This yields the active-mass estimate of the paper by the
dual lemma in PriceTransportMass.
-/

@[expose] public section
namespace SFM.PriceTransport.Mesh
open Finset Slab SlabSlack Travel
open scoped Classical
noncomputable section

variable {ι A β : Type*} {μ : SlabSlack.Law ℝ}

structure Phases (μ : SlabSlack.Law ℝ) (s : A → ι → ℝ) (N : ℕ) : Prop where
  range : ∀ t ∈ μ.support, 0 < t ∧ t ≤ 1
  exact : ∀ n ≤ N, ∀ a i, Exact μ (normScore (s a) i) (2^n)

variable {D : ι → ι → ℝ} {ρ : ι → ℝ} {s : A → ι → ℝ} {C L : ℝ}
    {N : ℕ} (h : Geometry D ρ s C L) (p : Phases μ s N)

include h in
theorem Geometry.phases [Fintype A] [Fintype ι] (N : ℕ) :
    ∃ μ, Phases μ s N := by
  let y := fun z : Fin (N+1) × A × ι => normScore (s z.2.1) z.2.2
  let k := fun z : Fin (N+1) × A × ι => 2 ^ z.1.val
  obtain ⟨μ,ht,hm⟩ := common y k (fun z => norm_bound (h.bound _ _))
    (fun z => by unfold k; exact pow_pos (by decide) _)
  exact ⟨μ, ht, fun n hn a i => hm (⟨n,Nat.lt_succ_of_le hn⟩,a,i)⟩

private theorem abs_moment {x y : ℝ} {K : ℕ}
    (hx : Exact μ x K) (hy : Exact μ y K) (h : x ≤ y) :
    μ.mean (fun t => |(key x t K : ℝ) - key y t K|) = K * |x-y| := by
  have he (t : ℝ) : |(key x t K : ℝ) - key y t K| = (key y t K : ℝ) - key x t K :=
    abs_sub_comm _ _ |>.trans (abs_of_nonneg (sub_nonneg.mpr
      (by exact_mod_cast key_mono h t K)))
  simp_rw [he]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  have hμ : μ.mean (fun t => (key y t K : ℝ) - key x t K) =
      μ.mean (fun t => (key y t K : ℝ)) - μ.mean (fun t => (key x t K : ℝ)) := by
    simp only [Law.mean, mul_sub, sum_sub_distrib]
  rw [hμ,hy.moment,hx.moment]
  ring

theorem Exact.abs {x y : ℝ} {K : ℕ}
    (hx : Exact μ x K) (hy : Exact μ y K) :
    μ.mean (fun t => |(key x t K : ℝ) - key y t K|) = K * |x-y| := by
  rcases le_total x y with h | h
  · exact abs_moment hx hy h
  · simp_rw [abs_sub_comm (key x _ K : ℝ), abs_sub_comm x]
    exact abs_moment hy hx h

def change (s : A → ι → ℝ) (n : ℕ) (i j : ι) (a : A) (t : ℝ) :=
  |(signature s n t i a : ℝ) - signature s n t j a|

include p in
theorem Phases.movement {n : ℕ} (hn : n ≤ N) (i j : ι) (a : A) :
    scale n * μ.mean (change s n i j a) = |s a i - s a j| := by
  unfold change signature
  rw [(p.exact n hn a i).abs (p.exact n hn a j), norm_diff, scale]
  have hp : (0 : ℝ) < (2^n : ℕ) := by positivity
  field_simp

variable [Fintype A] [Fintype ι] [DecidableEq ι] [LinearOrder β] (e : ι ↪ β)

theorem union_cost (s : A → ι → ℝ) (n : ℕ) (ρ : ι → ℝ) (i j : ι) (t : ℝ) :
    hit (rep e ρ s n) i j t ≤ ∑ a, change s n i j a t := by
  unfold hit
  split
  · exact sum_nonneg fun _ _ => abs_nonneg _
  next he =>
    have hne : signature s n t i ≠ signature s n t j := fun heq =>
      he (owner_eq _ _ _ _ heq)
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
    have hh : (1 : ℝ) ≤ change s n i j a t := by
      unfold change
      rcases lt_or_gt_of_ne ha with h | h
      · have hs : (signature s n t i a : ℝ) + 1 ≤ signature s n t j a := by exact_mod_cast h
        rw [abs_sub_comm]
        exact le_trans (by linarith : (1:ℝ) ≤ (signature s n t j a : ℝ) -
          signature s n t i a) (le_abs_self _)
      · have hs : (signature s n t j a : ℝ) + 1 ≤ signature s n t i a := by exact_mod_cast h
        exact le_trans (by linarith : (1:ℝ) ≤ (signature s n t i a : ℝ) -
          signature s n t j a) (le_abs_self _)
    exact hh.trans (single_le_sum (f := fun b => change s n i j b t)
      (fun _ _ => abs_nonneg _) (mem_univ a))

include h p

theorem Geometry.expected_hit {n : ℕ} (hn : n ≤ N) (i j : ι) :
    scale n * μ.mean (hit (rep e ρ s n) i j) ≤
      (Fintype.card A : ℝ) * L * D i j := by
  refine (mul_le_mul_of_nonneg_left (μ.mono
    (fun t _ => union_cost e s n ρ i j t)) (scale_pos n).le).trans ?_
  have he : μ.mean (fun t => ∑ a, change s n i j a t) =
      ∑ a, μ.mean (change s n i j a) := by
    simp only [Law.mean, mul_sum]
    rw [sum_comm]
  rw [he, mul_sum]
  simp_rw [p.movement hn]
  simpa only [card_univ,nsmul_eq_mul,mul_assoc] using
    sum_le_card_nsmul univ (fun a => |s a i - s a j|) (L * D i j) (fun a _ => h.lip a i j)

variable (g : ι → ℝ)

theorem Geometry.level_mass {n : ℕ} (hn : n ≤ N) :
    scale n * μ.mean (fun t => mass (rep e ρ s n t) g) ≤
      (2*((Fintype.card A : ℝ)*L)+1) * Transport.W (cost D ρ) (balanced g) :=
  dual μ (rep e ρ s n) g (scale_pos n).le h.nonneg (fun i => (h.radii i).1)
    (fun _ _ _ ha => owner_active _ _ _ _ ha)
    (mul_nonneg (Nat.cast_nonneg _) h.lip_nn) (h.expected_hit p e hn)

theorem Geometry.total_mass :
    μ.mean (fun t => ∑ n ∈ range (N+1), scale n * mass (rep e ρ s n t) g) ≤
      ((N : ℝ)+1) * ((2*((Fintype.card A : ℝ)*L)+1) *
        Transport.W (cost D ρ) (balanced g)) := by
  have hm := sum_le_card_nsmul (range (N+1))
    (fun n => scale n * μ.mean (fun t => mass (rep e ρ s n t) g)) _
    (fun n hn => h.level_mass p e g (Nat.le_of_lt_succ (mem_range.mp hn)))
  rw [card_range, nsmul_eq_mul, Nat.cast_succ] at hm
  refine le_trans (le_of_eq ?_) hm
  simp only [Law.mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end
end SFM.PriceTransport.Mesh
