module

public import SFM.EpochCountsScores
public import SFM.SparseSelected
public import SFM.SparsePhaseSelection

/-!
# Interleaving the paid sparse pilots

The order agrees with the common selector on the product of the fresh
trial number and the stored phase number. Each phase may be repeated.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField Board FiniteMenu FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {ι Y Z V : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype Z] [Nonempty Z]
  [DecidableEq V] {K M b : ℕ} {q : ι → ℝ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {U : Finset ι} {φ : ℕ → ι → ℝ} {ζ ε : ℝ}
  (P : Plan q φ K M h R ζ U ε b) (i : Families K) (w : Rows M)
  {s : Budget.Scale} {n m N : ℕ} {D : ι → ι → ℝ} {a δ u C : ℝ}
  {y : Y → ι → ℝ} {z : Z → ι → ℝ} {A : ι → Finset V} {L : List ι}
  (B : Prepared s n m N a δ u (R i.1) C D q y z)
  (H : Reference n A q L) (d : ℕ) (t : Instruction V ι → ℝ)
  (proj : Finset V → Addr n) (G : Global n) {r v : ℕ}
  (x : Fin r → P.Ticket i w × Fin m) (old : Fin v → Fin m) (enabled : Fin r → Prop)
  {paid : List (Addr n)}

theorem score_vector (ha : Listed G.numbers ((d:ℝ)^2))
    (hm : ∀ j, enabled j → ∀ k,
      Nonempty ((P.program i w B H (x j).1 (x j).2 (old k)).T.Measured
        (priorAtoms A (R i.1) i.2 w q) proj G paid t)) :
    ∃ p : Trial.Scores G.aggregate G.numbers (r*v), ∀ j, enabled j → ∀ k,
      let e := Phase.index j k
      (p.M e).Supported paid ∧ (p.L e).Supported paid ∧
        ∀ f off, (p.M e).eval f + (p.L e).eval f / (p.a e : ℝ) =
          P.score i w B H d t (fun U => f (proj U)-off) (x j) (old k) := by
  let active := fun e : Fin (r*v) => enabled (finProdFinEquiv.symm e).1
  let amount := fun (e : Fin (r*v)) (f : Addr n → ℝ) (off : ℝ) =>
    P.score i w B H d t (fun U => f (proj U)-off)
      (x (finProdFinEquiv.symm e).1) (old (finProdFinEquiv.symm e).2)
  have hv : ∀ e, active e → Trial.Formula G paid ((d:ℝ)^2) (amount e) :=
    fun _ h => Trial.of_scene (hm _ h _) _
  obtain ⟨p,hp⟩ := Trial.bundle active amount ha hv
  refine ⟨p,fun j hj k => ?_⟩
  have hh := hp (Phase.index j k)
  simp only [active,amount,Phase.index,Equiv.symm_apply_apply] at hh ⊢
  exact hh hj

end
end SFM.Sparse.Parity.Plan
