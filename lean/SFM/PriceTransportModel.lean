module

public import SFM.PriceTransportRowsPaid
public import SFM.PriceTransportCorrection
public import SFM.RepairTieStage
public import SFM.RepairBinUnchanged

/-!
# The physical and live alphabets of the absolute sampler

The records are stored on the birth alphabet. Collapsing labels
induces live rows, with physical addresses obtained by expanding a
live subset and including the upper pins. Their measured tables and
base vectors are independent of the mesh and phase.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset MeasuredSample Repair Repair.Phases Repair.Phases.Scores SignBase CountSort
open scoped Classical
noncomputable section

structure Model (α β γ ι Z : Type) [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder γ] where
  step : ℝ
  pos : 0 < step
  top : ℕ
  old : α → ℕ
  now : ι → ℕ
  birth : Z → α → ℝ
  live : Z → ι → ℝ
  priority : α ↪ γ
  pick : ι ↪ α
  index : α → Option ι
  resolve : α → α
  section_eq : ∀ i, index (pick i) = some i
  resolve_eq : ∀ a i, index a = some i → resolve a = pick i
  proj : Finset α → Finset β
  sub : ∀ f, IsSubmodular f → IsSubmodular (f ∘ proj)
  radius : ℕ → ℝ
  collapse : ∀ n : ℕ, (ordered (2^n) step old birth).Collapse
    (ordered (2^n) step now live) top index
  old_balanced : ∀ n : ℕ, (ordered (2^n) step old birth).Balanced
  balanced : ∀ n : ℕ, (ordered (2^n) step now live).Balanced

namespace Model
variable {α β γ ι Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder γ]
    (A : Model α β γ ι Z)

def before (n : ℕ) := ordered (2^n) A.step A.old A.birth
def after (n : ℕ) := ordered (2^n) A.step A.now A.live
def rank := A.pick.trans A.priority
def center := Scores.center A.step A.now
def fields := LiveProgress.score A.live A.center
def images := A.proj ∘ (A.before 0).lift A.top A.index
def table := Tie.quotient (A.before 0) A.top A.index A.proj
def reference (f : Table β) := greedyOn (sorted A.rank A.now) (A.table f) univ
def tieValues := Tie.tick A.step ∘ Tie.site A.now

def radii := A.radius ∘ A.now

def front (n : ℕ) : Front α ι Z :=
  ⟨A.before n, A.after n, A.top, A.index, A.pick, A.resolve, A.collapse n,
    A.section_eq, A.resolve_eq, A.old_balanced n, A.balanced n,
    ordered_plain_mono _ A.pos.le _ _⟩

abbrev localType (n : ℕ) (t : ℝ) (b : ℕ) := Fin ((A.front n).atoms t b).card
def targetOrder (m : ℕ) : Option (Fin m) ↪ ℕ :=
  (Fintype.equivFin _).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩

def embed (n : ℕ) (t : ℝ) (b : ℕ) : A.localType n t b ↪ ι :=
  (A.front n).labels t b

theorem bins (n : ℕ) (t : ℝ) (b : ℕ) : (A.after n).InBin t (A.embed n t b) b :=
  (A.front n).in_bin t b

def target (n : ℕ) (t : ℝ) (b : ℕ) : Option (A.localType n t b) ↪ ℕ :=
  targetOrder _

def rows (n : ℕ) (t : ℝ) : Rows β ι γ ℕ Z (A.localType n t) where
  scores := A.after n
  phase := t
  emb := A.embed n t
  bins := A.bins n t
  proj := A.images
  sub f hf := lift_submodular _ _ _ (A.sub f hf)
  priority := A.rank
  target := A.target n t
  radii := A.radii
  width := Mesh.scale n

theorem row_eq (n : ℕ) (t : ℝ) (b : ℕ) :
    (A.rows n t).row b =
      (A.front n).bin t b A.sub A.priority A.radius (Mesh.scale n) targetOrder := rfl

theorem normalized (f : Table β) : A.table f ∅ = 0 := sub_self _
theorem submodular {f : Table β} (hf : IsSubmodular f) : IsSubmodular (A.table f) :=
  (A.rows 0 0).submodular hf

theorem isBase {f : Table β} (hf : IsSubmodular f) : IsBase (A.table f) (A.reference f) :=
  isBase_greedyOn _ (A.submodular hf) (A.normalized f)

theorem maximizes (f : Table β) :
    Widths.lovasz (A.table f) A.center = ∑ i, A.center i * A.reference f i := by
  refine Greedy.greedyOn_attains (sorted A.rank A.now) (A.normalized f) _ ?_
  intro i j h
  have hij := ((sorted_lt _ _ _ _).mp h).elim le_of_lt (fun h => h.1.ge)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) A.pos.le

theorem injective : Function.Injective A.tieValues := by
  intro i j h
  apply Tie.unique A.now
  exact_mod_cast (mul_right_cancel₀ A.pos.ne' (show
    (Tie.site A.now i : ℝ) * A.step = (Tie.site A.now j : ℝ) * A.step from h))

theorem plain (n : ℕ) : Monotone (A.after n).plain :=
  ordered_plain_mono _ A.pos.le _ _

end Model
end
end SFM.PriceTransport

