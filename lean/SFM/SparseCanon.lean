module
public import SFM.SparseNaturalMetric
public import SFM.SparseSceneScale
public import SFM.BaseFieldBuild
public import SFM.BaseFieldMirrorBuilt
public import SFM.InternalPriceSortBuild

/-!
# A canonical local design

The data used to choose the ordering implementation are independent
of the ambient atom type, prior, and current payment metric. Positions
are numbered from the left of the enlarged row in the fixed tie order.
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField BaseField.Slots Repair
open scoped Classical
noncomputable section

@[ext] structure Canon (s : Budget.Scale) (Y Z : Type) (n N l : ℕ)
    (a b u h C : ℝ) where
  q : Fin l → ℝ
  main : Y → Fin l → ℝ
  tie : Z → Fin l → ℝ
  F : Finset (Fin l)
  G : Finset (Fin l)
  realized : ∃ D, NaturalMetric.Valid C main tie D ∧
    (∀ i j, |q i - q j| ≤ 16 * D i j) ∧
    (∀ i j, i ≠ j → SceneScale.floor s ≤ D i j)
  tracks : Tracks N a b u q main
  order : (List.finRange l).Pairwise fun i j => q j ≤ q i
  span : ∀ i j, q i - q j ≤ 2*h
  size : s.n = n
  cardinal : l ≤ n
  one : 1 ≤ C
  small : C ≤ s.p 1
  pitch : u ≤ h
  height : h ≤ 8

namespace Canon

variable {s : Budget.Scale} {Y Z : Type} {n N l : ℕ} {a b u h C : ℝ}
  (K : Canon s Y Z n N l a b u h C)

def D := NaturalMetric.top C K.main K.tie

theorem lip (i j : Fin l) : |K.q i - K.q j| ≤ 16 * K.D i j := by
  obtain ⟨_,hv,hl,_⟩ := K.realized
  exact (hl i j).trans (mul_le_mul_of_nonneg_left (hv.le i j) (by norm_num))

theorem separate (i j : Fin l) (hne : i ≠ j) :
    SceneScale.floor s ≤ K.D i j := by
  obtain ⟨_,hv,_,hs⟩ := K.realized
  exact (hs i j hne).trans (hv.le i j)

variable [Fintype Y] [Fintype Z]

theorem valid : NaturalMetric.Valid C K.main K.tie K.D :=
  K.realized.choose_spec.1.valid

def scene : Scene (Fin l) (Fin l) (Fin l) Y where
  atom := Port.atOne
  disjoint i j hij := by simp [Port.atOne,hij]
  label := id
  q := K.q
  z := K.main
  D := K.D
  metric := K.valid.metric
  C := C
  one := K.one
  separates := K.valid.main
  lip := K.lip
  F := K.F
  G := K.G
  N := N
  a := a
  b := b
  u := u
  h := h
  tracks := K.tracks
  pitch := K.pitch
  span := K.span
  n := n
  size := lt_of_lt_of_le (by decide) (SceneScale.large K.size)
  depth := SceneScale.depth n
  levels := SceneScale.depth_pos K.size
  depth_le := SceneScale.depth_upper K.size
  d := SceneScale.floor s
  floor := s.positive _
  lower := SceneScale.lower K.size
  upper := SceneScale.upper K.size K.small K.tracks.positive.le (K.pitch.trans K.height)
  aspect i j := SceneScale.aspect K.size K.small K.tracks.positive.le (K.pitch.trans K.height)
    (K.valid.bounded i j)
  tie_aspect i j := SceneScale.tie K.size (K.valid.bounded i j)

def witness : K.scene.Witness Z where
  z := K.tie
  C := C
  one := K.one
  separates := K.valid.tie

theorem segment : K.scene.Segment ∅ (List.finRange l) :=
  ⟨List.nodup_finRange _,by simp,by rw [List.length_finRange]; exact K.cardinal,
    fun i _ j _ h => K.separate i j h⟩

theorem stock : K.scene.Stock :=
  K.segment.stock (fun i => ⟨i,List.mem_finRange _,rfl⟩)

variable [Nonempty Y] [Nonempty Z]

def design := Scene.fixedDesign K.witness K.stock K.segment K.order

theorem built : K.design.Built K.witness ∅ :=
  Scene.fixedBuilt K.witness K.stock K.segment K.order

end Canon
end
end SFM.Sparse

