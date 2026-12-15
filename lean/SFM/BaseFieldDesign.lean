module

public import SFM.BaseFieldRectangle
public import SFM.BaseFieldSortPrice

/-!
# A complete public comparison list for one measured trial

The installation is shared by all later permutations of the tiles
and all interleavings of the two ordered sides. The two measured terms
use only the exact sort loss, the angular gap, and the pilot caps.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Interleave PriceTransport Slots
noncomputable section

variable {α ι B Z Z' : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    [Fintype Z'] {R : Scene α ι B Z} {P : Finset α} {l : List ι}

theorem measuredBill_append (A : ι → Finset α) (f : Finset α → ℝ)
    (t : Instruction α ι → ℝ) (a b : List (Instruction α ι)) :
    measuredBill A f t (a ++ b) = measuredBill A f t a + measuredBill A f t b := by
  simp only [measuredBill,List.map_append,List.sum_append]

theorem measuredBill_nn (R : Scene α ι B Z) (a : List (Instruction α ι))
    {f : Finset α → ℝ} (hf : IsSubmodular f) (t : Instruction α ι → ℝ) :
    0 ≤ measuredBill R.atom f t a := by
  apply List.sum_nonneg
  intro r hr
  obtain ⟨I,_,rfl⟩ := List.mem_map.mp hr
  exact I.nonnegative R.atom f R.disjoint hf _

namespace Scene

def totalCalls (R : Scene α ι B Z) (k : ℕ) :=
  R.callsAt (Nat.clog 2 k) k + 2 * R.keys.length + R.keys.length ^ 2

structure Design (R : Scene α ι B Z) (l : List ι) where
  bands : R.Bands l
  sorting : List (Instruction α ι)
  collection : List (Instruction α ι)
  crossing : List (Instruction α ι)

namespace Design
variable (T : R.Design l)

def initial := T.sorting ++ (T.collection ++ T.crossing)

def acts := T.initial.map Instruction.anchor

def L (f : Finset α → ℝ) (t : Instruction α ι → ℝ) :=
  measuredBill R.atom f t T.acts

def M (f : Finset α → ℝ) (P : Finset α) (t : Instruction α ι → ℝ) :=
  R.loss f P l + 16 * measuredBill R.atom f (stored t) T.collection +
    2 * R.h * R.gap f P l

def supports (t : Instruction α ι → ℝ) := ∀ I ∈ T.acts, I.phase (t I)

def good (f : Finset α → ℝ) (t : Instruction α ι → ℝ) :=
  ∀ I ∈ T.acts, I.cost R.atom f (t I) ≤ I.target R.atom f

def output (R : Scene α ι B Z) (l v : List ι) := R.band l 3 ++ v ++ R.band l 0

/-- A legal interleaving after arbitrary stable rearrangements by signature. -/
def Allowed (v : List ι) :=
  ∃ (L' : Fin T.bands.n → List ι) (R' : Fin T.bands.m → List ι) (p : ι → Bool),
    (∀ i, Path.Within R.tileKey (T.bands.left i) (L' i)) ∧
    (∀ j, Path.Within R.tileKey (T.bands.right j) (R' j)) ∧
    v.filter p = rows L' ∧ v.filter (fun x => !p x) = rows R'

def Executable (P : Finset α) :=
  ∀ v, T.Allowed v → ∃ a, Ledger R.atom P l (output R l v) a ∧
    R.Ready a ∧ a.map Instruction.anchor = T.acts ∧
    ∀ f, IsSubmodular f → ∀ t, T.supports t →
      R.score f P l - R.score f P (output R l v) ≤ T.M f P t

structure Built (W : R.Witness Z') (P : Finset α) : Prop where
  ready : R.Ready T.acts
  length : T.acts.length ≤ R.totalCalls (R.positions l)
  empty : R.positions l = 0 → T.acts = []
  executable : T.Executable P
  drop : ∀ f, IsSubmodular f → R.Drop f P l (R.sorted l)
  sort : ∀ f, IsSubmodular f → bill R.atom f T.sorting ≤
    tieCoefficient W * W.J f P l + R.costAt (Nat.clog 2 (R.positions l)) * R.residual f P l
  collect : ∀ f, IsSubmodular f → bill R.atom f T.collection ≤
    R.collectionFactor * R.residual f P l
  cross : ∀ f, IsSubmodular f → bill R.atom f T.crossing ≤
    (R.keys.length:ℝ)^2 * (R.collectionFactor *
      (R.residual f P l + 30 * mult Z * (R.h * R.gap f P l)))

theorem supports.collection {T : R.Design l} {t : Instruction α ι → ℝ}
    (h : T.supports t) : ∀ I ∈ T.collection, I.phase (stored t I) := by
  intro I hi
  have hm : I ∈ T.initial := List.mem_append_right _ (List.mem_append_left _ hi)
  exact (Instruction.anchor_phase I (t I.anchor)).mp (h _ (List.mem_map_of_mem hm))

theorem good.initial {T : R.Design l} {f : Finset α → ℝ} {t : Instruction α ι → ℝ}
    (h : T.good f t) : ∀ I ∈ T.initial, I.cost R.atom f (stored t I) ≤ I.target R.atom f := by
  intro I hi
  simpa only [stored,Instruction.anchor_cost,Instruction.anchor_target]
    using h _ (List.mem_map_of_mem hi)

theorem l_eq (f : Finset α → ℝ) (t : Instruction α ι → ℝ) :
    T.L f t = measuredBill R.atom f (stored t) T.sorting +
      (measuredBill R.atom f (stored t) T.collection +
       measuredBill R.atom f (stored t) T.crossing) := by
  rw [L,acts,measuredBill_anchor,initial,measuredBill_append,measuredBill_append]

theorem m_nn {f : Finset α → ℝ} (h : R.Segment P l) (ho : R.Ordered l)
    (hf : IsSubmodular f) (t : Instruction α ι → ℝ) : 0 ≤ T.M f P t :=
  add_nonneg (add_nonneg (h.loss_nn hf ho)
    (mul_nonneg (by norm_num) (measuredBill_nn R _ hf _)))
    (mul_nonneg (mul_nonneg zero_le_two (R.tracks.positive.le.trans R.pitch))
      (R.gap_nn _ _ hf))

theorem l_nn {f : Finset α → ℝ} (hf : IsSubmodular f) (t : Instruction α ι → ℝ) :
    0 ≤ T.L f t := measuredBill_nn R _ hf _

end Design
end Scene
end
end SFM.BaseField
