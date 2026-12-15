module

public import SFM.SparseCanonRow

/-!
# Reusing the payment metric of every fine sparse window

On a fine window each stored coordinate also appears among the
priority coordinates up to a translation. The envelope used to select
the comparison pilots therefore depends only on the stored list.
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField BaseField.Slots Repair
open scoped Classical
noncomputable section

namespace Canon
variable {s : Budget.Scale} {Y Y' Z : Type} {n N l : ℕ} {a b u h C : ℝ}
    (K : Canon s Y Z n N l a b u h C)

def Fine := ∀ z, ∃ y, ∀ i j, K.main y i - K.main y j = K.tie z i - K.tie z j

theorem Fine.envelope (g : K.Fine) :
    K.D = NaturalMetric.top C K.tie K.tie := by
  funext i j
  unfold D NaturalMetric.top
  apply congrArg sSup
  ext x
  constructor
  · rintro ⟨d,hd,hx⟩
    exact ⟨d,⟨hd.metric,hd.bounded,hd.tie,hd.tie⟩,hx⟩
  rintro ⟨d,hd,hx⟩
  refine ⟨d,⟨hd.metric,hd.bounded,?_,hd.tie⟩,hx⟩
  intro r t
  obtain ⟨z,hz⟩ := hd.tie r t
  obtain ⟨y,hy⟩ := g z
  exact ⟨y,by rw [hy]; exact hz⟩

variable {K}
theorem Fine.agree {K' : Canon s Y' Z n N l a b u h C} (g : K.Fine)
    (g' : K'.Fine) (hz : K.tie = K'.tie) : K.D = K'.D := by
  rw [g.envelope K,g'.envelope K',hz]

end Canon

namespace Board.Prepared
open Parity
variable {α Y Z : Type} [Fintype α] [DecidableEq α] [Fintype Y] [Fintype Z]
    {s : Budget.Scale} {n m N M : ℕ} {D : α → α → ℝ} {q : α → ℝ}
    {y : Y → α → ℝ} {z : Z → α → ℝ} {a δ u R C : ℝ} {L : List α}
    (B : Prepared s n m N a δ u R C D q y z)
    (hall : ∀ i, i ∈ L) (hnd : L.Nodup) (hs : L.Pairwise fun i j => q j ≤ q i)
    (hl : L.length ≤ n) (p : Fin 2) (w : Rows M) (j k : Fin m)
    (F G : Finset (Region R p w q))

omit [DecidableEq α] [Fintype Y] [Fintype Z] in
theorem canon_fine (hr : R ≤ s.n ^ ((-1:ℝ)/3)) :
    (B.canon hall hnd hs hl p w j k F G).Fine := by
  intro t
  refine ⟨.inr (.inl t),?_⟩
  intro i v
  let r := (selected R p w q L).get
  change old s R a δ u k z t (r i) - old s R a δ u k z t (r v) = z t (r i) - z t (r v)
  rw [old,ite_eq_left hr,difference]

end Board.Prepared
end
end SFM.Sparse
