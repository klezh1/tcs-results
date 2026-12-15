module

public import SFM.FiniteMenuPrimaryLottery
public import SFM.SparseStored

/-!
# A coded word of stored shifts
-/

@[expose] public section
namespace SFM.Sparse.Stored
open Finset SlabSlack BaseField FiniteMenu
open scoped Classical
noncomputable section

variable {m r K : ℕ} (hm : 0 < m) (hk : m^r ≤ K)

def words : PublicDraw (Fin r → Fin m) K :=
  ⟨trials (shifts hm) r, Lottery.ofBound _ (by
    simpa only [trials, Fintype.card_piFinset_const,shifts,card_univ,Fintype.card_fin] using hk)⟩

theorem words_rate (E : Fin m → ℝ) (J : ℝ)
    (ht : (trials (shifts hm) r).mean (missing E J) ≤ (1/2:ℝ)^r) :
    (∑ i, (words hm hk).codes.law.p i *
      (if missing E J ((words hm hk).codes.decode i) ≠ 0 then 1 else 0)) ≤ (1/2:ℝ)^r := by
  have he (t : Fin r → Fin m) : (if missing E J t ≠ 0 then (1:ℝ) else 0) = missing E J t := by
    split
    · next h =>
      symm
      refine prod_eq_one fun i _ => ?_
      exact ite_eq_right (fun hl => h ((missing_eq E J t).mpr ⟨i,hl⟩))
    · exact (not_ne_iff.mp ‹_›).symm
  simp only [he]
  exact ((words hm hk).codes.mean (missing E J)).trans_le ht

end
end SFM.Sparse.Stored
