module

public import SFM.FiniteMenuInstruction

/-!
# One public product draw and a paid minimum

Select the least minimizing index by the signs of paid affine differences.
The chance that even this winner exceeds its target is exactly the
corresponding one-trial probability raised to the number of draws.
-/

@[expose] public section
namespace SFM.FiniteMenu.Contest
open Finset Kernels SlabSlack BaseField Parameters Catalogue
open scoped Classical
noncomputable section

variable {X : Type} {n r : ℕ} {G : Global n}

def first (v : Fin (r+1) → ℝ) : Fin (r+1) :=
  (BaseField.select (fun _ => True) v).getD 0

theorem least (v : Fin (r+1) → ℝ) (j : Fin (r+1)) : v (first v) ≤ v j := by
  obtain ⟨i, hi, _, hl⟩ := BaseField.selected (ok := fun _ => True) v ⟨0,trivial⟩
  simp only [first,hi,Option.getD_some]
  exact hl j trivial

theorem same {v w : Fin (r+1) → ℝ} (hc : ∀ i j, v i ≤ v j ↔ w i ≤ w j) :
    first v = first w := by
  have e := BaseField.select_congr (ok := fun _ => True) (ok' := fun _ => True)
    (score := v) (score' := w) (fun _ => Iff.rfl) (fun i j _ _ => hc i j)
  rw [first,first,e]

theorem read {l : List (Addr n)} {v : Fin (r+1) → Form (Addr n)}
    (hv : ∀ j, v j ∈ G.sums) (hs : ∀ j, (v j).Supported l) :
    ∃ choose : Menu.Signs G.I → Fin (r+1),
      ∀ x, choose (observe G.target x l) = first (fun j => (v j).eval x) :=
  decoder (fun _ => True) (fun x => first (fun j => (v j).eval x))
    (fun _ _ _ _ he => same (fun i j => compare_congr (G.compare (hv i) (hv j))
      (hs i) (hs j) he)) |>.imp (fun _ h x => h x trivial)

theorem all_fail (v : Fin (r+1) → ℝ) (a : ℝ) :
    (if a < v (first v) then (1:ℝ) else 0) = ∏ j, if a < v j then (1:ℝ) else 0 := by
  split
  · next h =>
    have he (j) : a < v j := h.trans_le (least v j)
    simp only [ite_eq_left (he _),prod_const_one]
  · next h =>
    exact (prod_eq_zero (mem_univ (first v)) (ite_eq_right h)).symm

theorem fail (μ : SlabSlack.Law X) (v : X → ℝ) (a : ℝ) (r : ℕ) :
    (trials μ (r+1)).mean
      (fun t => if a < v (t (first (v ∘ t))) then (1:ℝ) else 0) =
        μ.mean (fun x => if a < v x then (1:ℝ) else 0) ^ (r+1) := by
  rw [← trials_product]
  unfold SlabSlack.Law.mean
  exact sum_congr rfl fun t _ => congrArg (_ * ·) (all_fail (v ∘ t) a)

theorem fits (hn : 0 < n) (μ : SlabSlack.Law X) (hm : μ.support.card ≤ G.bound) :
    (trials μ (repeats n + 1)).support.card ≤ G.letters := by
  have hp : 1 ≤ repeats n := Nat.mul_pos (by decide) (layers_pos hn)
  have hb : 1 ≤ G.bound := Nat.succ_pos _
  simp only [trials,Fintype.card_piFinset_const]
  calc
    _ ≤ G.bound ^ (repeats n + 1) := Nat.pow_le_pow_left hm _
    _ ≤ G.bound ^ (2 * repeats n) := pow_le_pow_right₀ hb (by omega)
    _ = (G.bound * G.bound) ^ repeats n := by rw [pow_mul,sq]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega : G.bound ≤ 4*G.bound)) _

end
end SFM.FiniteMenu.Contest
