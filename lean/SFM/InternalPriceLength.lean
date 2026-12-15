module

public import SFM.InternalPricePilotSelector
public import SFM.RelativeGainCellCost
public import SFM.FilterParameters

/-!
# Query and signal lengths of the two readings

The fourth power applies to the size of one surviving slab. Bisection
of a selected pass takes only logarithmic depth in the number of atom
labels. The size of the public list of passes is charged in signal bits
only, with no enumeration of the site alphabet.
-/

@[expose] public section
namespace SFM.InternalPrice.Rates
open Finset Slab FilterTail PilotRoute LiveProgress.Frame.Windows
open scoped Classical
noncomputable section

variable {α ι σ : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] (D : Layout α ι σ) (s : Budget.Scale)

theorem one : 1 ≤ slabSize s :=
  Nat.ceil_pos.mpr (s.positive 32000)

theorem atoms (hs : ∀ z, (D.region z).card ≤ slabSize s) (i : ι) :
    (D.A i).card ≤ slabSize s := by
  by_cases h : D.leader i ∈ D.treated
  · obtain ⟨z,_,hz⟩ := mem_biUnion.mp h
    obtain ⟨j,hj,hi⟩ := (mem_cover_iff D.A (D.atoms z) _).mp hz
    have he : i = j := by
      by_contra hn
      exact disjoint_left.mp ((Competitor.partition_of_perm D (.refl _)).separate i j hn)
        (D.inside i) hi
    subst j
    refine (card_le_card ?_).trans (hs z)
    exact fun x hx => (mem_cover_iff D.A (D.atoms z) x).mpr ⟨i,hj,hx⟩
  · rw [D.outside_slab i (D.inside i) h, card_singleton]
    exact one s

theorem fourth : (slabSize s : ℝ) ^ 4 ≤ 16 * s.p 128000 := by
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (size_upper s) 4).trans ?_
  rw [mul_pow,show (4:ℕ) = 2+2 by decide,pow_add (s.p 32000), sq, s.mul,s.mul]
  norm_num

omit [DecidableEq ι] in
theorem exchange_length (hi : (Fintype.card ι : ℝ) ≤ s.n) :
    ((1 + 144 * slabSize s ^ 4 + calls ι : ℕ) : ℝ) ≤ allowance s := by
  have hc := ProbeLayout.clog_le s hi
  have hk := fourth s
  unfold calls depth allowance
  push_cast
  linarith only [hc,hk,scale_ge s (a := 1) (by decide),
    s.step_le (show (1 : ℤ) < 2 by decide), s.step_le (show (2 : ℤ) < 3 by decide),
    s.step_le (show (3 : ℤ) < 4 by decide), s.step_le (show (4 : ℤ) < 5 by decide),
    s.step_le (show (5 : ℤ) < 6 by decide), s.step_le (show (6 : ℤ) < 7 by decide),
    s.step_le (show (7 : ℤ) < 128000 by decide),
    s.step_le (show (128000 : ℤ) < 128001 by decide),
    s.step_le (show (128001 : ℤ) < 128002 by decide),
    s.step_le (show (128002 : ℤ) < 160000 by decide)]

theorem reference_length : ((1 + 36 * slabSize s ^ 4 : ℕ) : ℝ) ≤ allowance s := by
  have hi : (Fintype.card Unit : ℝ) ≤ s.n := by simpa using s.one_le
  refine le_trans ?_ (exchange_length s hi)
  exact_mod_cast (show 1 + 36 * slabSize s ^ 4 ≤ 1 + 144 * slabSize s ^ 4 + calls Unit by omega)

theorem less_n : allowance s ≤ s.n := (s.mono (by decide : (160000 : ℤ) ≤ 32000000)).trans_eq s.unit

theorem size_limit {n : ℕ} (hn : s.n = n) : 32 ≤ n := by
  have h := s.step_le (show (0:ℤ) < 32000000 by decide)
  rw [s.pzero, mul_one, s.unit, hn] at h
  exact_mod_cast h

theorem tape {n q b : ℕ} (hn : s.n = n) (hq : (q : ℝ) ≤ allowance s)
    (hb : b ≤ 5*n + n^48) : q + b + 1 ≤ n^50 := by
  have hs := size_limit s hn
  have hc : q ≤ n := Nat.cast_le.mp (hq.trans ((less_n s).trans_eq hn))
  have hr : n ≤ n^48 := Nat.le_self_pow (by decide : 48 ≠ 0) n
  have hp : 8 ≤ n ^ 2 := by nlinarith only [hs]
  rw [show (50:ℕ) = 48+2 by decide,pow_add]
  exact le_trans (by omega : q + b + 1 ≤ n^48 * 8) (Nat.mul_le_mul_left _ hp)

omit [Fintype σ] in
theorem depth_limit {n : ℕ} (hn : s.n = n) (hd : (D.depth : ℝ) ≤ s.p 1) :
    2 * D.depth ≤ n := by
  have he : 2 * (D.depth : ℝ) ≤ n := by
    rw [← hn,← s.unit]
    linarith only [hd,s.nn 1,s.step_le (show (1:ℤ) < 32000000 by decide)]
  exact_mod_cast he

omit [DecidableEq α] in
theorem reference_tape {n : ℕ} (hn : s.n = n) (ha : Fintype.card α ≤ n)
    (hc : Fintype.card σ ≤ n) :
    (1 + 36 * slabSize s ^ 4) + (Fintype.card α + 1 + Fintype.card σ) + 1 ≤ n^50 :=
  tape s hn (reference_length s) (by have := size_limit s hn; omega)

omit [DecidableEq ι] in
theorem exchange_tape {m n : ℕ} {W : Type} [Fintype W]
    (S : Setup (Fin m) ι W) (hn : s.n = n)
    (hi : Fintype.card ι ≤ n) (ha : m ≤ n) (hc : Fintype.card S.Address ≤ n^48) :
    (1 + 144 * slabSize s ^ 4 + calls ι) +
      (Fintype.card (Fin m) + Fintype.card (Fin m) + S.bits) + 1 ≤ n^50 := by
  refine tape s hn (exchange_length s (by rw [hn]; exact_mod_cast hi)) ?_
  have hl := Nat.clog_le_of_le_pow (hi.trans (Nat.lt_two_pow_self (n := n)).le)
  rw [Fintype.card_fin, Setup.bits, depth]
  have := size_limit s hn
  omega

end
end SFM.InternalPrice.Rates
