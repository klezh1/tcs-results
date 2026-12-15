module

public import SFM.LiveProgressBoostScale
public import SFM.CenterUpdateTilt
public import SFM.RepairDyadic

/-!
# Installing fields on the retained quotient

The base metric and the bank live on the full reset ground set.
Restrictions to active atoms occur after their construction. The
representative of each current atom is distinct for the reset metric,
and the fixed mesh pays for every such pair simultaneously.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset CenterUpdate BaseField Repair
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type*} [Fintype V] [Fintype Ω] [Fintype κ]
  {s : Budget.Scale} {d : ℕ} {H : Current s V Ω σ κ}

namespace Reset
variable (H)

def coeff (i : V) := H.coeff.a (H.reset.rep H.priority i)

theorem base_le (i j : V) : H.G.base i j ≤ 1 := by
  have hd := H.reset.raw_nn i j
  have hu := H.reset.raw_le i j
  have ha (l : V) : 0 ≤ coeff H l := H.coeff.nn _
  have hb (l : V) : coeff H l ≤ s.p (-15872000) := H.coeff.hi _
  have he : |coeff H i - coeff H j| ≤ s.p (-15872000) := abs_sub_le_iff.mpr
    ⟨sub_le_self _ (ha j) |>.trans (hb i), sub_le_self _ (ha i) |>.trans (hb j)⟩
  have ht := (discount_le (a := H.reset.raw i j) s).trans (mul_le_of_le_one_right (s.nn _) hu)
  have hw := (mul_le_of_le_one_right (ha i) hu).trans (hb i)
  change CenterUpdate.offset s (coeff H) H.reset.raw i j ≤ 1
  unfold CenterUpdate.offset
  linarith only [ht, hw, weight_upper (a := coeff H i) (b := coeff H j) hd, he,
    s.small (show (-15872000 : ℤ) < 0 by decide), s.small (show (-256 : ℤ) < 0 by decide)]

theorem floor (i j : V) :
    H.G.base i j = 0 ∨ s.p (-32000320) ≤ H.G.base i j := by
  by_cases he : H.reset.raw i j = 0
  · exact .inl (H.coeff.equal_base _ _ _ he)
  · exact .inr ((Sparse.discount_floor s (H.base_lower i j he)).trans (H.discount_le_base i j))

theorem span_unit (d : ℕ) : span (Dyadic.unit d) d = 1 := by
  simpa only [BaseField.span, Dyadic.size, Nat.cast_pow, Nat.cast_ofNat] using Dyadic.size_unit d

theorem bank {A : ℝ} (hA : 2 * (bins (Fintype.card V) : ℝ) ≤ A) (d : ℕ) :
    Nonempty (Bank H.G.base A (Dyadic.unit d) d) :=
  bank_exists ⟨⟨H.lo, mem_univ _⟩, fun i _ => H.G.base_pseudo.self i,
    fun i _ j _ => H.G.base_pseudo.symm i j,
    fun i _ j _ k _ => H.G.base_pseudo.triangle i j k⟩ (Dyadic.unit_pos d) hA _

variable {H} [Fintype α] [DecidableEq α] (P : H.Active α)

def lift : P.Index ↪ V where
  toFun := P.mark
  inj' i j he := by
    by_contra hn
    exact (P.distinct hn) (by rw [he,H.now.raw_pseudo.self])

theorem install : Sparse.Reset s H.G H.q (lift P) (coeff H ∘ lift P) :=
  Sparse.Reset.of_offset (fun i => H.coeff.nn (H.reset.rep H.priority i)) H.reset.raw_le
    (fun _ _ h => H.base_lower _ _ (mt (H.gap_zero _ _).mpr (P.distinct h))) rfl

theorem aligned (hr : H.rounding.toReal = Dyadic.point d) (i : P.Index) :
    Repair.aligned 0 (Dyadic.unit d) (P.angular i) := by
  change Repair.aligned 0 _ (H.rounding.toReal (H.score (P.mark i)))
  rw [hr]
  exact ⟨Dyadic.index d (H.score (P.mark i)), by simp [Dyadic.point, Folds.tick]⟩

theorem metric_floor {D : P.Index → P.Index → ℝ}
    (h : ∀ i j, edge H.G.base H.q (P.mark i) (P.mark j) ≤ D i j) :
    Boost.Floor s D P.angular := Boost.floor (install P) P.radius_floor h

def boosted (k : κ) (γ : ℝ) :=
  Boost.quotient H.G k H.q γ (lift P)

theorem boost_floor (k : κ) (γ : ℝ) :
    Boost.Floor s (boosted P k γ) P.angular :=
  metric_floor P (fun _ _ => le_max_left _ _)

theorem cost_le {k : κ} {γ : ℝ} (hb : s.p (-960000) ≤ H.G.factor k)
    (hγ : γ ≤ s.p (-14911999)) (i j : Option P.Index) :
    (boost_floor P k γ).scale.cost i j ≤ P.cost i j := by
  have hm (x y : P.Index) : boosted P k γ x y ≤ P.metric x y :=
    Boost.bounded H.G k H.q hb hγ _ _
  have ht := (boost_floor P k γ).cost_le hm i j
  cases i <;> cases j <;> exact ht

variable {A ε : ℝ} (S : Bank H.G.base A (Dyadic.unit d) d)

def primary (ε : ℝ) (k : PrimarySlot (Fintype.card V) d) :=
  primaryMap S ε H.q k ∘ lift P

omit [Fintype α] [DecidableEq α] in
theorem tick_lower (hd : Dyadic.Good s d) (i j : V) :
    H.G.base i j = 0 ∨ Dyadic.unit d ≤ H.G.base i j :=
  (floor H i j).imp_right fun h => hd.range.2.trans ((s.mono (by decide)).trans h)

theorem separates (hd : Dyadic.Good s d) (hε : ε < 1) (hA : 0 < A) (i j : P.Index) :
    ∃ k, edge H.G.base H.q (lift P i) (lift P j) ≤
      4 * |primary P S ε k i - primary P S ε k j| :=
  primary_separates S H.q hε (Dyadic.unit_pos d) hA _ _ (tick_lower hd _ _)
    ((base_le H _ _).trans_eq (span_unit _).symm)

theorem lip (hd : Dyadic.Good s d) (he : 0 ≤ ε) (hε : ε < 1)
    (hn : (d : ℝ) * ε ≤ 1/2) (hA : 0 ≤ A)
    (k : PrimarySlot (Fintype.card V) d) (i j : P.Index) :
    |primary P S ε k i - primary P S ε k j| ≤
      (2*A + 1) * edge H.G.base H.q (lift P i) (lift P j) :=
  primary_lip S H.q he hε hn (Dyadic.unit_pos d) hA _ _ (tick_lower hd _ _) k

theorem bound (he : 0 ≤ ε) (hε : ε < 1) (k : PrimarySlot (Fintype.card V) d) (i : P.Index) :
    |primary P S ε k i| ≤ 1 :=
  Boost.primary_range S H.q_range he hε (Dyadic.unit_pos d) (span_unit d).le k _

end Reset
end
end SFM.LiveProgress
