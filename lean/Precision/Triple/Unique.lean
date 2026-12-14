module

public import Precision.Triple.Certificates
public import Precision.Triple.Rigidity

/-!
Complementary slackness, full support and rigidity give uniqueness of
both optimal LP vectors. Only the five private vertices have zero price.
-/

@[expose] public section
namespace Precision.Triple
open Finset

theorem complementary {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    {e : E → Finset V} {x : E → ℚ} {y : V → ℚ}
    (hx : Matching e x) (hy : Cover e y) (he : ∑ i, x i = ∑ v, y v) :
    (∀ i, (∑ v ∈ e i, y v) = 1 ∨ x i = 0) ∧
    (∀ v, load e x v = 1 ∨ y v = 0) := by
  have ha (i : E) (_hi : i ∈ univ) : x i ≤ x i * (∑ v ∈ e i, y v) :=
    le_mul_of_one_le_right (hx.1 i) (hy.2 i)
  have hb (v : V) (_hv : v ∈ univ) : load e x v * y v ≤ y v :=
    mul_le_of_le_one_left (hy.1 v) (hx.2 v)
  have ea := sum_le_sum ha
  have eb := sum_le_sum hb
  rw [← pair_sum] at eb
  have eq := ea.antisymm (eb.trans he.ge)
  constructor
  · intro i
    apply mul_eq_mul_left_iff.mp
    simpa only [mul_one] using ((sum_eq_sum_iff_of_le ha).mp eq i (mem_univ i)).symm
  · intro v
    rw [pair_sum] at eq
    apply mul_eq_mul_right_iff.mp
    simpa only [one_mul] using (sum_eq_sum_iff_of_le hb).mp (eq.symm.trans he) v (mem_univ v)

def extend {n : ℕ} (f : Fin n → ℚ) (i : ℕ) : ℚ :=
  if hi : i < n then f ⟨i, hi⟩ else 0

@[simp] theorem extend_val {n : ℕ} (f : Fin n → ℚ) (i : Fin n) :
    extend f i.val = f i := by simp [extend, i.isLt]

theorem extend_tail {n : ℕ} (f : Fin n → ℚ) (i : ℕ) (hi : n ≤ i) :
    extend f i = 0 := by simp [extend, hi.not_gt]

variable {h : ℕ}

theorem matching_pos (hh : 6 ≤ h) (i : Fin (h+8)) : 0 < matching h i :=
  (wt_open hh i.isLt).1

theorem cover_support (hh : 6 ≤ h) (v : Fin (h+13)) :
    0 < cover h v ↔ v.val < h+8 := by
  constructor
  · intro hp
    by_contra! hn
    exact hp.ne' (wt_tail hn)
  · intro hv
    exact (wt_open hh hv).1

theorem matching_unique (hh : 6 ≤ h) (x : Fin (h+8) → ℚ)
    (hx : Matching (edge h) x) (he : ∑ i, x i = value h) : x = matching h := by
  have hs := (complementary hx (cover_feasible hh) (he.trans (cover_sum h).symm)).2
  have eq : extend x = wt h := by
    refine price_unique hh _ (extend_tail x) ?_
    intro i hi
    let v : Fin (h+13) := ⟨i, by omega⟩
    have hc : 0 < cover h v := (cover_support hh v).mpr hi
    have hl := (hs v).resolve_right hc.ne'
    rw [← core_sum hh hi _ (extend_tail x),
      ← Fin.sum_univ_eq_sum_range (fun j => if i ∈ raw h j then extend x j else 0)]
    simpa only [load, mem_edge, extend_val, v] using hl
  funext i
  exact (extend_val x i).symm.trans (congrFun eq i.val)

theorem cover_unique (hh : 6 ≤ h) (y : Fin (h+13) → ℚ)
    (hy : Cover (edge h) y) (he : ∑ v, y v = value h) : y = cover h := by
  have hs := complementary (matching_feasible hh) hy he.symm
  have eq : extend y = wt h := by
    apply price_unique hh
    · intro i hi
      rcases lt_or_ge i (h+13) with hv | hv
      · let v : Fin (h+13) := ⟨i, hv⟩
        obtain ⟨k, hk, e⟩ : ∃ k < 5, i = h+8+k := ⟨i-(h+8), by omega, by omega⟩
        have slack : load (edge h) (matching h) v < 1 := by
          rw [load_eq_mass, show v.val = h+8+k from e, private_mass hh hk]
          exact (wt_open hh (privateEdge_lt _ hk)).2
        exact (extend_val y v).trans ((hs.2 v).resolve_left slack.ne)
      · exact extend_tail y i hv
    · intro i hi
      let j : Fin (h+8) := ⟨i, hi⟩
      have tight := (hs.1 j).resolve_right (matching_pos hh j).ne'
      change ∑ v ∈ raw h j.val, extend y v = 1
      rw [← edge_image hh j, sum_image (fun _ _ _ _ e => Fin.val_injective e)]
      simpa only [extend_val] using tight
  funext v
  exact (extend_val y v).symm.trans (congrFun eq v.val)

end Precision.Triple
