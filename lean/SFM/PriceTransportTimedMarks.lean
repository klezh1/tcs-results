module

public import SFM.PriceTransportTimedChoice
public import SFM.PriceTransportAbsolute

/-!
# Ratio bills for projected marks and absolute transport

Each mixture adds at most one signal per alternative. Projecting to
the active alphabet or forming the signed pair needs no signals.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset MeasuredSample Slab SlabSlack
open scoped Classical
noncomputable section

namespace Marks
variable {α ι J I : Type} {S : Finset J} {M : J → Table α → ℝ}
    {v : J → Goal α (Bucket.Mark ι)} {h : History α} {q b : ℕ}
theorem timed [Fintype α] [DecidableEq α] (hm : ∀ j ∈ S, Measured h (M j))
    (hn : ∀ f, IsSubmodular f → ∀ j ∈ S, 0 ≤ M j f)
    (hv : ∀ j ∈ S, Timed h q b (discrete α (Bucket.Mark ι)) (v j)) :
    Timed h q (b+S.card) (discrete α (Bucket.Mark ι)) (mix S M v) :=
  Choice.timed hm hn hv (Timed.fixed _ _ _ _)

theorem timed_project [Fintype α] [DecidableEq α] (r : ι → Option I)
    {w : Goal α (Bucket.Mark ι)} (hv : Timed h q b (discrete α (Bucket.Mark ι)) w) :
    Timed h q b (discrete α (Bucket.Mark I)) (project r w) := hv.map _

end Marks

namespace Edge
variable {α ι : Type} (p : ι → Option ι) (M : Table α → ℝ) (v : Goal α (Bucket.Mark ι))
theorem timed [Fintype α] [DecidableEq α] {h : History α} {q b : ℕ}
    (hm : Measured h M) (hv : Timed h q b (discrete α (Bucket.Mark ι)) v) :
    Timed h q b (reader α (Option ι)) (fun f g => v f (fun z => g (read p (M f) z))) := by
  refine hv.continue_fixed (k := fun z f g => g (read p (M f) z)) (d := 0) (e := 0) ?_
  intro l hl z
  have hc : Measured l (fun f => coef (M f) z) := by
    rcases z with _ | ⟨i,b⟩
    · exact Measured.zero _
    · cases b
      · exact (hm.mono hl).neg
      · exact hm.mono hl
  exact timed_pair (x := child z) (y := parent p z) hc

end Edge

namespace Route
variable {α ι J : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype J]
  {p : J → ι → Option ι} {R : J → ℚ} {M : J → Table α → ℝ}
  {v : J → Goal α (Bucket.Mark ι)} {h : History α} {q b : ℕ}
theorem timed (hr : ∀ j, 0 < R j) (hm : ∀ j, Measured h (M j))
    (hn : ∀ f, IsSubmodular f → ∀ j, 0 ≤ M j f)
    (hv : ∀ j, Timed h q b (discrete α (Bucket.Mark ι)) (v j)) :
    Timed h q (b+Fintype.card J) (reader α (Option ι)) (draw p M v R).payoff := by
  apply Mixture.timed
  · intro j
    rw [show Mixture.weights unit (bill M R) j = bill M R j by
      funext f; simp [Mixture.weights,unit]]
    exact (hm j).scale (R j)
  · intro f hf j
    rw [Mixture.weights, unit, one_mul]
    exact mul_nonneg (Rat.cast_nonneg.mpr (hr j).le) (hn f hf j)
  · intro j
    have hc := Edge.timed (p j) (magnitude M R (cost M R) j) (v j)
      (measured_mag (hm j) (measured hm)) (hv j)
    exact hc.congr fun f hf g => (branch_law j (realized (hv j).compiles hf) g).symm

end Route

namespace Mesh
variable {ι α β A : Type} [Fintype ι] [LinearOrder β] (e : ι ↪ β)
    {ρ : ι → ℝ} {s : A → ι → ℝ} {t : ℝ} {N B : ℕ}
    {M : Fin (N+1) → Table α → ℝ} {v : Fin (N+1) → Goal α (Bucket.Mark ι)}
    {h : History α} {q b : ℕ}
theorem timed [Fintype α] [DecidableEq α] (hB : 0 < B)
    (hm : ∀ n, Measured h (M n)) (hn : ∀ f, IsSubmodular f → ∀ n, 0 ≤ M n f)
    (hv : ∀ n, Timed h q b (discrete α (Bucket.Mark ι)) (v n)) :
    Timed h q (b+(N+1)) (reader α (Option ι)) (absolute e ρ s t M v B).payoff := by
  simpa only [Fintype.card_fin, absolute] using
    Route.timed (p := parents e ρ s t) (radius_pos hB) hm hn hv

end Mesh
end
end SFM.PriceTransport
