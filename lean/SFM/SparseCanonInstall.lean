module
public import SFM.SparseCanonMirror

/-!
# Installing one ordinal comparison schedule

The equations preserve both measured prices for every subsequent
choice of the comparison phases.
-/

@[expose] public section
namespace SFM.Repair.Port.Mirror
open Finset BaseField
noncomputable section
variable {B α ι δ γ Z : Type} [DecidableEq B] [DecidableEq α]
    [Fintype δ] [DecidableEq δ] [Fintype γ] [DecidableEq γ] [Fintype Z]
    {L : Port B α ι} {R : Scene B B δ Z} {S : Scene α ι γ Z}
    (M : Mirror L R S)
    {l : List B} {Z' : Type} [Fintype Z']
    {W : R.Witness Z'} {W' : S.Witness Z'} (T : R.Design l)

include M in
theorem on_list (ht : T.Built W ∅) (hC : W.C = W'.C)
    (hz : ∀ t i, W.z t i = W'.z t (M.e i))
    {u : List ι} (hu : l.map L.e = u) :
    ∃ T' : S.Design u, T'.Built W' L.pre ∧
      T'.acts = T.acts.map (fun I => (L.push I).anchor) ∧
      ∀ f t, T'.M f L.pre t = T.M (f ∘ L.side) ∅ (BaseField.stored t ∘ L.push) ∧
        T'.L f t = T.L (f ∘ L.side) (BaseField.stored t ∘ L.push) := by
  subst u
  exact ⟨M.extend T,M.built T ht hC hz,M.acts T,fun f t => ⟨M.M_eq T f t,M.L_eq T f t⟩⟩

end
end SFM.Repair.Port.Mirror

namespace SFM.Sparse.Board.Prepared
open Finset BaseField BaseField.Slots Parity Repair
open scoped Classical
noncomputable section

variable {α Y Z V : Type} [Fintype α] [DecidableEq α] [Fintype Y] [Fintype Z]
  [DecidableEq V] {s : Budget.Scale} {n m N M : ℕ} {D : α → α → ℝ} {q : α → ℝ}
  {y : Y → α → ℝ} {z : Z → α → ℝ} {a δ u R C : ℝ} {L : List α}
  (B : Prepared s n m N a δ u R C D q y z)
  (hall : ∀ i, i ∈ L) (hnd : L.Nodup) (hs : L.Pairwise fun i j => q j ≤ q i)
  (hl : L.length ≤ n) (p : Fin 2) (w : Rows M) (j k : Fin m)
  (F G : Finset (Region R p w q))
  (A : α → Finset V) (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j))
  (b : Region R p w q) [Nonempty Z]

theorem canonical_install :
    let K := B.canon hall hnd hs hl p w j k F G
    let U := Port.window A R (number p w) q L hall hnd b
    ∃ T : (B.global A hA p w j k F G b).Design (selected R p w q L),
      T.Built (B.globalWitness A hA p w j k F G b) (priorAtoms A R p w q) ∧
      T.acts = K.design.acts.map (fun I => (U.push I).anchor) ∧
      ∀ f t, T.M f (priorAtoms A R p w q) t =
          K.design.M (f ∘ U.side) ∅ (BaseField.stored t ∘ U.push) ∧
        T.L f t = K.design.L (f ∘ U.side) (BaseField.stored t ∘ U.push) := by
  let K := B.canon hall hnd hs hl p w j k F G
  exact (B.mirror hall hnd hs hl p w j k F G A hA b).on_list
    (W':=B.globalWitness A hA p w j k F G b) K.design K.built rfl (fun _ _ => rfl)
    (Port.window_map A R (number p w) q L hall hnd b)

end
end SFM.Sparse.Board.Prepared
