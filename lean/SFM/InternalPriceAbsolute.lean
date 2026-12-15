module

public import SFM.InternalPricePrograms

/-!
# Drawing a single signed coordinate after the measured plan

Read the signs of the supported coordinate forms, select the signed
branch of each absolute value, and then apply one discard coin. This
construction works on an arbitrary menu of already supported caps.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels Transfer FiniteMenu FiniteMenu.Simulation MeasuredSample
open scoped Classical
noncomputable section

variable {Q K : Type} [Fintype K] {F G : Finset (Form Q)} {h : List Q} {q : ℕ}
  (hf : G ⊆ F) (hl : absoluteMenu G K ⊆ F) (B : Form Q) (hb : B ∈ F)

/-- The fallback is for syntactically possible records that a valid
run of the sign plan never reaches. -/
def oneCoordinate (l : List Q) (v : Menu.Signs ↥F) (y : K → ↥G) :
    Tree (menu F) (Option K) l 0 (Fintype.card K + 1) :=
  if H : B.Supported l ∧ ∀ i, (y i).val.Supported l then
    let u := (inclusion hf).decode v
    capped _ B (absolute_in y u hl) hb
      (fun i => absolute_supported (y i).property (H.2 i) u) H.1
  else .output none

theorem oneCoordinate_payoff [Fintype Q] (x : Q → ℝ) (y : K → ↥G)
    (sB : B.Supported h) (sy : ∀ i, (y i).val.Supported h) (w : Weights K)
    (hw : ∀ i, w.mass i =
      if B.eval x < ∑ j, |(y j).val.eval x| then 0 else |(y i).val.eval x| / B.eval x)
    (g : Option K → ℝ) :
    payoff (menu F) x g (oneCoordinate hf hl B hb h (observe F x h) y) =
      ∑ i, w.prob i * g i := by
  rw [oneCoordinate, dite_eq_left ⟨sB, sy⟩]
  have he (i : K) :
      (absolute (y i).property ((inclusion hf).decode (observe F x h))).eval x =
        |(y i).val.eval x| := by
    unfold FiniteMenu.observe
    rw [Simulation.decode_eq]
    exact eval_absolute _ (sy i) _
  refine capped_payoff _ B _ hb _ _ x ?_ w ?_ g
  · intro i
    rw [he]
    exact abs_nonneg _
  · intro i
    simpa only [he] using hw i

/-- Run the paid plan inside a larger menu and sample the signed
coordinate. The extra address is fixed before seeing the input. -/
def readCoordinate (a : Q) (t : Plan Q (Menu.Signs ↥G) (K → ↥G) q) :
    Tree (menu F) (Option K) h (0 + 1 + q) (Fintype.card K + 1) :=
  after hf a (oneCoordinate hf hl B hb) t

theorem readCoordinate_payoff [Fintype Q] (a : Q)
    (t : Plan Q (Menu.Signs ↥G) (K → ↥G) q) (x : Q → ℝ) (w : Weights K)
    (sB : B.Supported h)
    (hs : let z := SignOracle.finish (observe G) x h t
          ∀ i, (z.2 i).val.Supported z.1)
    (hw : let y := (SignOracle.finish (observe G) x h t).2
          ∀ i, w.mass i =
            if B.eval x < ∑ j, |(y j).val.eval x| then 0 else |(y i).val.eval x| / B.eval x)
    (g : Option K → ℝ) :
    payoff (menu F) x g (readCoordinate (h := h) hf hl B hb a t) =
      ∑ i, w.prob i * g i := by
  rw [readCoordinate, payoff_after]
  apply oneCoordinate_payoff hf hl B hb _ _ _ _ w hw
  · exact support_mono sB fun _ hi =>
      List.mem_cons_of_mem _ (finish_contains (observe G) x h t _ hi)
  · exact fun i => support_mono (hs i) fun _ hi => List.mem_cons_of_mem _ hi

end
end SFM.InternalPrice
