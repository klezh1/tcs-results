module

public import SFM.RelativeGainDepthCode
public import SFM.RestrictionAuditSearch

/-!
# Integer computation of the leading-constant-one query bound

The integer floor already gives the ceiling when the two integer powers
are equal. Otherwise add one. Thus search at the precise asymptotic bound
does not need to evaluate a real power. Both the threshold dimension and
its proof enter the search only through erased arguments.
-/

@[expose] public section
namespace SFM.ValueTree.Affine.Search

def ceilingCap (n a b : ℕ) : ℕ :=
  let k := integerCap 1 n a b
  if n^a ≤ k^b then k else k+1

theorem ceilingCap_eq (n a b : ℕ) {r : ℝ} (he : r * (b:ℝ) = a)
    (hb : b ≠ 0) (hr : 0 ≤ r) (hr' : r ≤ 2) :
    ceilingCap n a b = ⌈(n:ℝ)^r⌉₊ := by
  let x := (n:ℝ)^r
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let k := integerCap 1 n a b
  have hk : k = ⌊x⌋₊ := by
    simpa only [Nat.cast_one,one_mul] using integerCap_eq 1 n a b he hb hr hr'
  have hrp : x^b = ((n^a:ℕ):ℝ) := by
    simpa only [Nat.cast_one,one_mul,one_pow] using rational_pow 1 n a b he
  have ht : x ≤ (k:ℝ) ↔ n^a ≤ k^b := by
    rw [← pow_le_pow_iff_left₀ hx (Nat.cast_nonneg _) hb,hrp,← Nat.cast_pow]
    exact Nat.cast_le
  change (if n^a ≤ k^b then k else k+1) = ⌈x⌉₊
  split
  next hy =>
    refine le_antisymm ?_ (Nat.ceil_le.mpr (ht.mpr hy))
    rw [hk]
    exact (Nat.cast_le (α := ℝ)).mp ((Nat.floor_le hx).trans (Nat.le_ceil x))
  next hn =>
    refine le_antisymm (Nat.succ_le_of_lt (lt_of_not_ge fun h =>
      hn (ht.mp (Nat.ceil_le.mp h)))) (Nat.ceil_le.mpr ?_)
    rw [hk,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one x).le

def exactCap (n : ℕ) : ℕ := ceilingCap n 1999999 1000000

theorem exactCap_eq (n : ℕ) : exactCap n = ⌈(n:ℝ)^((2:ℝ)-1/1000000)⌉₊ :=
  ceilingCap_eq n _ _ (by norm_num) (by decide) (by norm_num) (by norm_num)

def ExactAbove (N : ℕ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α], N ≤ Fintype.card α →
    Solves α (exactCap (Fintype.card α))

theorem exact_of_eventual
    (large : ∃ N, ∀ (α : Type) [Fintype α] [DecidableEq α], N ≤ Fintype.card α →
      Solves α ⌈(Fintype.card α:ℝ)^((2:ℝ)-1/1000000)⌉₊) :
    ∃ N, ExactAbove N := by
  obtain ⟨N,hN⟩ := large
  refine ⟨N,?_⟩
  intro α _ _ hn
  rw [exactCap_eq]
  exact hN α hn

variable {N : ℕ} (H : ExactAbove N) (α : Type) [Fintype α] [DecidableEq α] [Encodable α]
    (hn : N ≤ Fintype.card α)

def exactSolver : {c : Code α (exactCap (Fintype.card α)) // Valid c} :=
  search (H α hn)

theorem exact_certified :
    let c := (exactSolver H α hn).val
    c.2.2.length = 2^c.2.1 ∧
      (∀ p ∈ c.2.2, ∀ x, (run x (tree c.1 p)).1 ≤
        ⌈(Fintype.card α:ℝ)^((2:ℝ)-1/1000000)⌉₊) ∧
      ∀ x : Finset α → ℝ, IsSubmodular x →
        (2:ℝ)/3 ≤ success (c.2.2.map (tree c.1)) x := by
  obtain ⟨hl,hq,hp⟩ := (exactSolver H α hn).property
  refine ⟨hl,?_,hp⟩
  intro p he x
  exact (hq p he x).trans (exactCap_eq _).le

end SFM.ValueTree.Affine.Search

