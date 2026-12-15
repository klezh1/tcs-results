module

public import SFM.BaseFieldFactor
public import SFM.BaseFieldBuild

/-!
# Common physical atom type across unequal windows

An ordering scene may first be constructed on the subtype of a
single window. Extending its label map outside the window lets every
installation in the family use the same physical atom type. The value
on unused atoms is irrelevant to all costs.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport PriceTransport.Pass Slots
noncomputable section

variable {α ι ρ B Z Z' : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    (R : Scene α ρ B Z) (e : ρ ↪ ι) (A : ι → Finset α)
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (b : B)

def lift : Scene α ι B Z where
  atom := A
  disjoint := ha
  label := Function.extend e R.label (fun _ => b)
  q := R.q
  z := R.z
  D := R.D
  metric := R.metric
  C := R.C
  one := R.one
  separates := R.separates
  lip := R.lip
  F := R.F
  G := R.G
  N := R.N
  a := R.a
  b := R.b
  u := R.u
  h := R.h
  tracks := R.tracks
  pitch := R.pitch
  span := R.span
  n := R.n
  size := R.size
  depth := R.depth
  levels := R.levels
  depth_le := R.depth_le
  d := R.d
  floor := R.floor
  lower := R.lower
  upper := R.upper
  aspect := R.aspect
  tie_aspect := R.tie_aspect

def lift_witness {R : Scene α ρ B Z} (W : R.Witness Z') (e : ρ ↪ ι) (A : ι → Finset α)
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (b : B) :
    (R.lift e A ha b).Witness Z' := ⟨W.z,W.C,W.one,W.separates⟩

theorem lift_label (i : ρ) : (R.lift e A ha b).label (e i) = R.label i :=
  e.injective.extend_apply R.label (fun _ => b) i

theorem lift_stock (hs : R.Stock) : (R.lift e A ha b).Stock := ⟨hs.size,hs.separated⟩

theorem lift_ordered {l : List ρ} (ho : R.Ordered l) :
    (R.lift e A ha b).Ordered (l.map e) :=
  List.Pairwise.map e (fun i j hij => by
    rw [lift_label,lift_label]
    exact hij) ho

theorem lift_positions (l : List ρ) :
    (R.lift e A ha b).positions (l.map e) = R.positions l := by
  rw [positions,positions,Runs.occupied,Runs.occupied,List.map_map]
  have he : ((R.lift e A ha b).q ∘ (R.lift e A ha b).label) ∘ e = R.q ∘ R.label := by
    ext i
    simp only [Function.comp_apply,lift_label]
    rfl
  rw [he]

variable (he : ∀ i, A (e i) = R.atom i)
include he

theorem lift_cover (l : List ρ) : cover A (l.map e) = cover R.atom l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,cover,cover,he,ih]

theorem lift_segment {P : Finset α} {l : List ρ} (hs : R.Segment P l) :
    (R.lift e A ha b).Segment P (l.map e) := by
  refine ⟨hs.nodup.map e.injective,?_,by rw [List.length_map]; exact hs.size,?_⟩
  · change Disjoint P (cover A _)
    rw [lift_cover R e A he]
    exact hs.before
  · intro i hi j hj hij
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
    rw [cost,lift_label,lift_label]
    exact hs.separate x hx y hy (fun h => hij (congrArg e h))

theorem lift_table (f : Finset α → ℝ) (P : Finset α) (l : List ρ) :
    (R.lift e A ha b).localTable f P (l.map e) = R.localTable f P l := by
  ext S
  have hh : expand A (l.map e) (R.lift e A ha b).label S =
      expand R.atom l R.label S := by
    ext x
    simp only [expand_mem,List.mem_map]
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,hs,hx⟩
      rw [lift_label] at hs
      rw [he] at hx
      exact ⟨i,hi,hs,hx⟩
    · rintro ⟨i,hi,hs,hx⟩
      exact ⟨e i,⟨i,hi,rfl⟩,by rwa [lift_label],by rwa [he]⟩
  unfold localTable quotient
  change f (P ∪ expand A _ _ S) - f P = _
  rw [hh]

theorem lift_coord (f : Finset α → ℝ) (P : Finset α) (l : List ρ) :
    coordinate A P (R.lift e A ha b).label f (l.map e) =
      coordinate R.atom P R.label f l := by
  ext i
  simp only [coordinate]
  induction l generalizing P with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,scan,scan,price,price,lift_label,he,ih]

theorem lift_residual (f : Finset α → ℝ) (P : Finset α) (l : List ρ) :
    (R.lift e A ha b).residual f P (l.map e) = R.residual f P l := by
  have ht := R.lift_table e A ha b he f P l
  unfold localTable at ht
  unfold residual scanWeighted
  rw [ht]
  exact congrArg (weighted R.N R.b R.u R.h R.q R.z R.F R.G _)
    (R.lift_coord e A ha b he f P l)

theorem lift_gap (f : Finset α → ℝ) (P : Finset α) (l : List ρ) :
    (R.lift e A ha b).gap f P (l.map e) = R.gap f P l := by
  rw [gap,gap,R.lift_table e A ha b he]
  rfl

theorem lift_J [Fintype Z'] (W : R.Witness Z')
    (f : Finset α → ℝ) (P : Finset α) (l : List ρ) :
    (lift_witness W e A ha b).J f P (l.map e) = W.J f P l := by
  rw [Witness.J,Witness.J,R.lift_table e A ha b he]
  rfl

end
end SFM.BaseField.Scene
