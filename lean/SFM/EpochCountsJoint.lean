module

public import SFM.FiniteMenuInstall
public import SFM.Budget

/-!
# Joining two schedules

The two trial families can share a single calibration lottery. Removing
some windows before the lottery preserves validity and charges only the
remaining operations.
-/

@[expose] public section
namespace SFM.FiniteMenu.Schedule
open BaseField Catalogue

variable {α ι : Type} {n : ℕ} {G : Global n} {s : Budget.Scale}
    {a b : List (Instruction α ι)}

theorem cost_append (a b : List (Instruction α ι)) (n : ℕ) :
    cost (a ++ b) n = cost a n + cost b n := by
  rw [cost,List.map_append,List.sum_append]
  rfl

theorem cost_part (h : a.Sublist b) : cost a n ≤ cost b n :=
  (h.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem Fits.joint (A : Fits a G) (B : Fits b G) (h : s.n = n)
    (la : (a.length : ℝ) ≤ s.p 31999825) (lb : (b.length : ℝ) ≤ s.p 31999825)
    (ca : (cost a n:ℝ) ≤ s.p 31999840) (cb : (cost b n:ℝ) ≤ s.p 31999840) :
    Fits (a ++ b) G ∧ (a ++ b).length ≤ n ∧ (cost (a ++ b) n:ℝ) ≤ s.p 31999841 := by
  have hl : (a ++ b).length ≤ n := by
    rw [List.length_append]
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_add,← h,← s.unit]
    exact (add_le_add la lb).trans (by
      linarith only [s.nn 31999825,s.step_le (show (31999825:ℤ) < 32000000 by decide)])
  have hc : (cost (a ++ b) n:ℝ) ≤ s.p 31999841 := by
    rw [cost_append,Nat.cast_add]
    exact (add_le_add ca cb).trans (by
      linarith only [s.nn 31999840,s.step_le (show (31999840:ℤ) < 31999841 by decide)])
  have hg : cost (a ++ b) n ≤ n := Nat.cast_le.mp (hc.trans
    ((s.mono (by decide : (31999841:ℤ) ≤ 32000000)).trans_eq (s.unit.trans h)))
  refine ⟨⟨A.input,A.sized,A.capacity,hl.trans (Nat.le_self_pow (by decide) _),
    hg.trans G.ground_le,?_,?_⟩,hl,hc⟩
  · exact fun I hi => (List.mem_append.mp hi).elim (A.steps I) (B.steps I)
  · exact fun I hi => (List.mem_append.mp hi).elim (A.heights I) (B.heights I)

theorem initial_price {t u : List (Addr n)}
    (h : (cost a n:ℝ) ≤ s.p 31999841)
    (ht : (t.length:ℝ) ≤ s.p 31999758) (hu : (u.length:ℝ) ≤ s.p 31999758) :
    ((t ++ u).length:ℝ) + (cost a n:ℝ) ≤ 1/8 * (1/2 * s.p 1 * s.p 31999936) := by
  rw [List.length_append,Nat.cast_add,mul_assoc (1/2:ℝ),s.mul]
  have h₁ := s.step_le (show (31999758:ℤ) < 31999841 by decide)
  change _ ≤ 1/8 * (1/2 * s.p 31999937)
  have h₂ := s.step_le (show (31999841:ℤ) < 31999937 by decide)
  linarith! only [s.nn 31999758,h,ht,hu,h₁,h₂]

end SFM.FiniteMenu.Schedule
