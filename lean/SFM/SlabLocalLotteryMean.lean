module

public import SFM.SlabLocalLotteryStage

/-!
# Integrating a signed score over the batch

The continuation after a disclosed draw is deterministic. On all
positive words its terminal values are known, so the continuation
likelihood sums to one. The argument does not assume that the score
is positive or bounded uniformly in the prior.
-/

@[expose] public section
namespace SFM.SlabLocal.Lottery
open Finset Prior InformationCost
open scoped Classical
noncomputable section

variable {X : Type*} {μ : SlabSlack.Law X} {K : ℕ}
    {Ω Code Q A R Y ι : Type} {S : List Q → Type} [Fintype R]
    (P : Kernels.Problem Ω Code Q A R Y S) (x : ι → Ω)
    (L : FiniteMenu.Lottery μ K) (ask : X → List Q) (q : ℕ)
    (r : R) (y : Y) (check : Fin K → R → ι → Prop)

local notation "m₀" => (machine S L ask r y check)

theorem weighted (j : ι) (h : List Q)
    (v : List (Letter R (Fin K)) → ℝ) (w : Fin K → ℝ)
    (hv : ∀ (i : Fin K) (l : List (Letter R (Fin K))), l.length = q+1 →
      0 < (m₀).likelihood P x none h j (.inr (.inr i)::l) → v (.inr (.inr i)::l) = w i) :
    (∑ l : Word R (Fin K) (q+2),
       (m₀).likelihood P x none h j (List.ofFn l) * v (List.ofFn l)) =
      ∑ i, L.law.p i * w i := by
  rw [sum_words (fun l => (m₀).likelihood P x none h j l * v l)]
  have hz (e : Letter R (Fin K))
      (he : (Action.draw (h := h) L.law).prob P x j e = 0) :
      (∑ l : Word R (Fin K) (q+1), (m₀).likelihood P x none h j (e::List.ofFn l) *
        v (e::List.ofFn l)) = 0 := by
    refine sum_eq_zero fun l _ => ?_
    rw [Machine.likelihood]
    change (Action.draw (h := h) L.law).prob P x j e * _ * _ = _
    rw [he,zero_mul,zero_mul]
  simp only [Letter,Fintype.sum_sum_type]
  rw [sum_eq_zero (fun _ _ => hz _ rfl),sum_eq_zero (fun _ _ => hz _ rfl),zero_add,zero_add]
  refine sum_congr rfl fun i _ => ?_
  have total := (m₀).likelihood_total P x (some (i,ask (L.decode i),r)) h j (q+1)
  calc
    _ = ∑ l : Word R (Fin K) (q+1),
        (m₀).likelihood P x none h j (.inr (.inr i)::List.ofFn l) * w i := by
          refine sum_congr rfl fun l _ => ?_
          rcases ((m₀).likelihood_nonneg P x none h j
            (.inr (.inr i)::List.ofFn l)).eq_or_lt with hl | hl
          · rw [← hl,zero_mul,zero_mul]
          · rw [hv i _ List.length_ofFn hl]
    _ = L.law.p i * w i := by
      rw [← sum_mul]
      simp only [Machine.likelihood, ← mul_sum]
      exact congrArg (· * w i)
        (show L.law.p i * _ = L.law.p i from (congrArg (L.law.p i * ·) total).trans (mul_one _))

theorem row_mean (hq : ∀ z ∈ μ.support, (ask z).length = q)
    (j : ι) (h : List Q) (hr : r = PolicyTrace.reply P (x j) h)
    (v : Local K Q R → List Q → Prop → ℕ → ℝ) :
    (∑ l : Word R (Fin K) (q+2),
      let w := List.ofFn l
      let z := (m₀).finish none h w
      (m₀).likelihood P x none h j w *
        v z.1 z.2 ((m₀).passes none h w) ((m₀).calls none h w)) =
      ∑ i, let g := Repair.post (ask (L.decode i)) h
           let a := PolicyTrace.reply P (x j) g
           L.law.p i * v (some (i,[],a)) g (check i a j) q := by
  refine weighted P x L ask q r y check j h
    (fun l => v ((m₀).finish none h l).1 ((m₀).finish none h l).2
      ((m₀).passes none h l) ((m₀).calls none h l))
    (fun i => let g := Repair.post (ask (L.decode i)) h
              let a := PolicyTrace.reply P (x j) g
              v (some (i,[],a)) g (check i a j) q) ?_
  intro i l hl hp
  obtain ⟨hf,hk,hc⟩ := results P x L ask q r y check hq h i j hr l hl hp
  rw [hf,propext hk,hc]

end
end SFM.SlabLocal.Lottery
