module

public import SFM.LiveProgressLaunch
public import SFM.BaseFieldMeasured

/-!
# Primary windows and their paid masks

The two signs have fixed masks for every recorded threshold. A side
may be reversed by negating the field before forming the windows.
This exchanges the two lists, preserving the prefix, charge and all
required paid addresses.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Primary
open Finset Slab Widths BaseField Folds RelativeGain MeasuredSample RestrictionAudit
open scoped Classical
noncomputable section

structure Field (ι W : Type) where
  angle : W → ι → ℝ
  threshold : W → ℝ
  depth : W → ℕ

variable {α ι σ β Ω W : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] [LinearOrder β]
  {D : Layout α ι σ} {r : α ↪ β} {t : Slab.Scale ι}

omit [Fintype ι] in
theorem four_swap {Q : Type} [DecidableEq Q] (proj : Finset ι → Q) (S T : Finset ι) :
    Repair.four proj S T = Repair.four proj T S := by
  rw [Repair.four, Repair.four, inter_comm S T, union_comm S T, insert_comm]

namespace Field
variable (Z : Field ι W) (q : ι → ℝ)

def left (w : W) := Plus q (Z.angle w) (Z.threshold w)
def right (w : W) := Minus q (Z.angle w) (Z.threshold w)
def common (w : W) :=
  upperSet (q + Z.angle w) (Z.threshold w) ∩ upperSet (q - Z.angle w) (Z.threshold w)

def flip : Field ι W := ⟨fun w => - Z.angle w, Z.threshold, Z.depth⟩

theorem left_flip (w : W) : Z.flip.left q w = Z.right q w := by
  simp only [left, right, flip, Plus, Minus, sub_eq_add_neg, neg_neg]

theorem right_flip (w : W) : Z.flip.right q w = Z.left q w := by
  simp only [left, right, flip, Plus, Minus, sub_eq_add_neg, neg_neg]

theorem common_flip (w : W) : Z.flip.common q w = Z.common q w := by
  simp only [common, flip, sub_eq_add_neg, neg_neg]
  exact inter_comm _ _

def windows (A : Frame D r t Ω) : A.Windows W where
  pre w := (Z.common D.q w).biUnion D.A
  prob w := 1 / 2 ^ Z.depth w
  nn _ := by positivity
  mass w o := profile (Sparse.oracle A o) D.q (Z.angle w) (Z.threshold w)

theorem mass_flip (A : Frame D r t Ω) (w : W) (o : Ω) :
    (Z.flip.windows A).mass w o = (Z.windows A).mass w o := by
  simp only [windows, flip, profile, gap, sub_neg_eq_add, ← sub_eq_add_neg]
  rw [inter_comm, union_comm, add_comm]

variable {Q γ : Type} [DecidableEq Q] [DecidableEq γ] [Fintype γ]
  (ρ : Labels γ α) (paid : List (Finset γ))

def MasksPaid (proj : Finset ι → Q) (l : List Q) : Prop :=
  ∀ w, Repair.four proj (upperSet (q + Z.angle w) (Z.threshold w))
    (upperSet (q - Z.angle w) (Z.threshold w)) ⊆ l.toFinset

theorem paid_of_primary {proj : Finset ι → Q} {l : List Q}
    (hp : ∀ w, Repair.primary q (Z.angle w) proj ⊆ l.toFinset) :
    Z.MasksPaid q proj l :=
  fun w => (Repair.primary_cover q (Z.angle w) proj (Z.threshold w)).trans (hp w)

theorem paid_flip {proj : Finset ι → Q} {l : List Q}
    (hp : Z.MasksPaid q proj l) : Z.flip.MasksPaid q proj l := by
  intro w
  simp only [flip,sub_neg_eq_add,← sub_eq_add_neg]
  rw [four_swap]
  exact hp w

theorem receipt (A : Frame D r t Ω)
    (hp : Z.MasksPaid D.q (Masks.project ρ D.A) paid)
    (w : W) {u v : List ι} (hu : u.toFinset = Z.left D.q w)
    (hv : v.toFinset = Z.right D.q w) :
    Paid (available ρ paid) ((Z.windows A).pre w)
      (Interleave.cover D.A u) (Interleave.cover D.A v) := by
  rw [Sparse.cover_set, Sparse.cover_set, hu, hv]
  have ht := Masks.receipt ρ paid D.A (by rw [four_swap]; exact hp w :
    Repair.four (Masks.project ρ D.A) (upperSet (D.q - Z.angle w) (Z.threshold w))
      (upperSet (D.q + Z.angle w) (Z.threshold w)) ⊆ paid.toFinset)
  rw [inter_comm] at ht
  exact ht

end Field
end
end SFM.LiveProgress.Reset.Primary
