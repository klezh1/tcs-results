module
public import SFM.SparseSceneScale
public import SFM.SparsePayment
public import SFM.BaseFieldSupport

/-!
# A concrete scene on one enlarged window

The local domain consists of the atoms of the whole enlargement.
A recorded support's fresh fields and the stored transport list share
one board. The tie witness always uses the original transport list.
-/

@[expose] public section
namespace SFM.Sparse.Board
open Finset BaseField BaseField.Slots Parity
noncomputable section

variable {α Y Z V : Type} [Fintype α] [DecidableEq α] [Fintype Y] [Fintype Z]
  [DecidableEq V] {s : Budget.Scale} {n m N M : ℕ} {D : α → α → ℝ} {q : α → ℝ}
  {y : Y → α → ℝ} {z : Z → α → ℝ} {a δ u R C : ℝ}

structure Prepared (s : Budget.Scale) (n m N : ℕ) (a δ u R C : ℝ)
    (D : α → α → ℝ) (q : α → ℝ) (y : Y → α → ℝ) (z : Z → α → ℝ) : Prop where
  setup : Board m N a δ u q y z
  payment : Payment s n D q z C
  pitch : u ≤ R
  ratio : R ≤ s.p 1 * u
  height : R ≤ 8
  pad : ∀ t : Fintype α, Function.Surjective (@code α Y t)

namespace Prepared

variable (B : Prepared s n m N a δ u R C D q y z)
  (A : α → Finset V) (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j))
  (p : Fin 2) (w : Rows M) (j k : Fin m) (F G : Finset (Region R p w q))

def scene : Scene V (Region R p w q) (Region R p w q) (Fields α Y Z) where
  atom := A ∘ labels R p w q
  disjoint i l h := hA _ _ (fun he => h ((labels R p w q).injective he))
  label := id
  q := q ∘ labels R p w q
  z t := fields s R N a δ u j k q y z t ∘ labels R p w q
  D i l := D i.val l.val
  metric := ⟨fun i => B.payment.metric.self i.val,
    fun i l => B.payment.metric.symm i.val l.val,
    fun i l t => B.payment.metric.triangle i.val l.val t.val⟩
  C := C
  one := B.payment.one
  separates i l := B.setup.separates (B.pad _) B.payment.metric.self B.payment.one
    B.payment.separates B.payment.coarse B.ratio j k i.val l.val
  lip i l := B.payment.lip i.val l.val
  F := F
  G := G
  N := N
  a := a
  b := midpoint a δ u
  u := u
  h := R
  tracks := (B.setup.tracks s R j k).pullback (labels R p w q)
  pitch := B.pitch
  span := row_span (B.setup.fresh.positive.trans_le B.pitch)
  n := n
  size := lt_of_lt_of_le (by decide) (SceneScale.large B.payment.size)
  depth := SceneScale.depth n
  levels := SceneScale.depth_pos B.payment.size
  depth_le := SceneScale.depth_upper B.payment.size
  d := SceneScale.floor s
  floor := s.positive _
  lower := SceneScale.lower B.payment.size
  upper := SceneScale.upper B.payment.size B.payment.small B.setup.fresh.positive.le
    (B.pitch.trans B.height)
  aspect i l := SceneScale.aspect B.payment.size B.payment.small B.setup.fresh.positive.le
    (B.pitch.trans B.height) (B.payment.bounded B.setup.positions i.val l.val)
  tie_aspect i l := SceneScale.tie B.payment.size
    (B.payment.bounded B.setup.positions i.val l.val)

def witness : (B.scene A hA p w j k F G).Witness Z where
  z t := z t ∘ labels R p w q
  C := C
  one := B.payment.one
  separates i l := B.payment.separates i.val l.val

theorem signature_match {x l : Region R p w q}
    (hs : let T := B.scene A hA p w j k F G
          signature T.N T.b T.u T.q T.z x = signature T.N T.b T.u T.q T.z l) :
    Match u q y x.val l.val ∧ (R ≤ s.n ^ ((-1:ℝ)/3) → Match u q z x.val l.val) :=
  B.setup.restricted_slots j k (labels R p w q) (x := x) (w := l) hs

end Prepared
end
end SFM.Sparse.Board
