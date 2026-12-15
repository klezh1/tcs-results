module

public import SFM.BaseFieldScene

/-!
# Sharing a measured pilot across endpoint orders

An installation is keyed by its public pilot and the multiset of
source labels. The two actual endpoint orders do not enter its
calibration, query set, or bill. Use the canonical key to look up
the phase even if both orders are chosen after the measurements.
-/

@[expose] public section
noncomputable section
namespace SFM.BaseField
open Finset Interleave PriceTransport

variable {α ι : Type} {u v : List ι}

namespace Instruction
variable (I : Instruction α ι)

/-- A new pair of actual endpoint orders on the original pilot. -/
def reorder (u v : List ι) (hw : Path.Within I.tile u v) : Instruction α ι :=
  { I with old := u, newOrder := v, stable := hw }

/-- Change just the target. -/
def retarget (v : List ι) (hw : Path.Within I.tile I.old v) : Instruction α ι :=
  I.reorder I.old v hw

/-- A phase lookup key. Only the multiset of source labels is used
to normalize the endpoint orders. -/
def anchor : Instruction α ι :=
  let l := (I.old : Multiset ι).toList
  I.reorder l l (fun _ ↦ rfl)

theorem anchor_perm : I.old.Perm I.anchor.old := by
  change I.old.Perm (I.old : Multiset ι).toList
  rw [← Multiset.coe_eq_coe,Multiset.coe_toList]

theorem anchor_reorder (hu : I.old.Perm u) (hw : Path.Within I.tile u v) :
    (I.reorder u v hw).anchor = I.anchor := by
  simp only [anchor,reorder,Multiset.coe_eq_coe.mpr hu]

@[simp] theorem anchor_retarget (hw : Path.Within I.tile I.old v) :
    (I.retarget v hw).anchor = I.anchor := I.anchor_reorder (.refl _) hw

@[simp] theorem anchor_anchor : I.anchor.anchor = I.anchor :=
  I.anchor_reorder I.anchor_perm (fun _ ↦ rfl)

theorem reorder_phase (hw : Path.Within I.tile u v) (t : ℝ) :
    (I.reorder u v hw).phase t ↔ I.phase t := Iff.rfl

@[simp] theorem anchor_phase (t : ℝ) : I.anchor.phase t ↔ I.phase t := Iff.rfl

@[simp] theorem anchor_passes : I.anchor.passes = I.passes := rfl

@[simp] theorem anchor_overhead (r : ℕ) : I.anchor.overhead r = I.overhead r := rfl

@[simp] theorem anchor_capped (n : ℕ) : I.anchor.Capped n ↔ I.Capped n := Iff.rfl

@[simp] theorem anchor_pre : I.anchor.pre = I.pre := rfl

variable [DecidableEq α] (A : ι → Finset α) (f : Finset α → ℝ)

theorem reorder_reads (hu : I.old.Perm u) (hw : Path.Within I.tile u v) (t : ℝ) :
    (I.reorder u v hw).reads A t = I.reads A t :=
  Pilot.reads_perm A I.pre I.old u (I.pilot t) hu.symm

theorem reorder_cost (hu : I.old.Perm u) (hw : Path.Within I.tile u v) (t : ℝ) :
    (I.reorder u v hw).cost A f t = I.cost A f t :=
  (I.pilot t).cap_perm A I.pre I.old u hu.symm f

theorem reorder_target (hu : I.old.Perm u) (hw : Path.Within I.tile u v) :
    (I.reorder u v hw).target A f = I.target A f := by
  have he : quotient A I.pre u I.tile f = quotient A I.pre I.old I.tile f := by
    ext S
    have he' : expand A u I.tile S = expand A I.old I.tile S := by
      ext x
      simp only [expand_mem,hu.mem_iff]
    rw [quotient,quotient,he']
  change 8 * (I.passes:ℝ) * diameter I.distance (quotient A I.pre u I.tile f) = _
  rw [he]
  rfl

theorem reorder_setup (hu : I.old.Perm u) (hw : Path.Within I.tile u v) (r : ℕ) :
    (I.reorder u v hw).setup A r = I.setup A r := by
  have he : I.board.cost A I.pre u I.tile = I.board.cost A I.pre I.old I.tile := by
    funext t f
    exact I.reorder_cost A f hu hw t
  change Selection.best I.board.lottery (I.board.cost A I.pre u I.tile) r = _
  rw [he]
  rfl

theorem reorder_valid (hu : I.old.Perm u) (hw : Path.Within I.tile u v)
    (D : ι → ι → ℝ) (d : ℝ) :
    (I.reorder u v hw).Valid A D d ↔ I.Valid A D d := by
  simp only [Valid,reorder,← hu.nodup_iff,← Path.cover_perm A hu,
    Pilot.FitsOn,← hu.mem_iff]
  rfl

@[simp] theorem anchor_reads (t : ℝ) : I.anchor.reads A t = I.reads A t :=
  I.reorder_reads A I.anchor_perm (fun _ ↦ rfl) t

@[simp] theorem anchor_cost (t : ℝ) : I.anchor.cost A f t = I.cost A f t :=
  I.reorder_cost A f I.anchor_perm (fun _ ↦ rfl) t

@[simp] theorem anchor_target : I.anchor.target A f = I.target A f :=
  I.reorder_target A f I.anchor_perm (fun _ ↦ rfl)

@[simp] theorem anchor_setup (r : ℕ) : I.anchor.setup A r = I.setup A r :=
  I.reorder_setup A I.anchor_perm (fun _ ↦ rfl) r

@[simp] theorem anchor_valid (D : ι → ι → ℝ) (d : ℝ) :
    I.anchor.Valid A D d ↔ I.Valid A D d :=
  I.reorder_valid A I.anchor_perm (fun _ ↦ rfl) D d

end Instruction

variable {a b : List (Instruction α ι)} {t : Instruction α ι → ℝ}

/-- Take a phase at the installed key, independently of endpoints. -/
def stored (t : Instruction α ι → ℝ) (I : Instruction α ι) := t I.anchor

@[simp] theorem stored_anchor (t : Instruction α ι → ℝ) (I : Instruction α ι) :
    stored t I.anchor = stored t I := by simp [stored]

theorem stored_reorder (t : Instruction α ι → ℝ) (I : Instruction α ι) (hu : I.old.Perm u)
    (hw : Path.Within I.tile u v) :
    stored t (I.reorder u v hw) = stored t I := by rw [stored,stored,I.anchor_reorder hu hw]

variable [DecidableEq α] {A : ι → Finset α} {P : Finset α}

@[simp] theorem bill_anchor (A : ι → Finset α) (f : Finset α → ℝ)
    (a : List (Instruction α ι)) :
    bill A f (a.map Instruction.anchor) = bill A f a := by
  simp [bill,Function.comp_def]

@[simp] theorem measuredBill_anchor (A : ι → Finset α) (f : Finset α → ℝ)
    (t : Instruction α ι → ℝ) (a : List (Instruction α ι)) :
    measuredBill A f t (a.map Instruction.anchor) = measuredBill A f (stored t) a := by
  simp [measuredBill,Function.comp_def,stored]

theorem read_anchor (A : ι → Finset α) (t : Instruction α ι → ℝ)
    (a : List (Instruction α ι)) :
    (a.map Instruction.anchor).flatMap (fun I ↦ I.reads A (t I)) =
      a.flatMap (fun I ↦ I.reads A (stored t I)) := by
  simp [List.flatMap_map,stored]

theorem Scene.Ready.of_anchor {B Z : Type} [Fintype B] [DecidableEq B] [Fintype Z]
    {R : Scene α ι B Z} (h : R.Ready a)
    (hk : ∀ I ∈ b, I.anchor ∈ a.map Instruction.anchor) : R.Ready b := by
  constructor
  · intro I hi
    obtain ⟨J,hJ,he⟩ := List.mem_map.mp (hk I hi)
    have h' : J.anchor.Valid R.atom R.cost R.d ∧ J.anchor.passes ≤ R.K := by
      simpa using h.1 J hJ
    rw [he] at h'
    simpa using h'
  · intro I hi
    obtain ⟨J,hJ,he⟩ := List.mem_map.mp (hk I hi)
    have h' : J.anchor.Capped R.n ∧ Fintype.card J.anchor.X ≤ R.n := h.2 J hJ
    rw [he] at h'
    exact h'

theorem Scene.Ready.anchors {B Z : Type} [Fintype B] [DecidableEq B] [Fintype Z]
    {R : Scene α ι B Z} (h : R.Ready a) : R.Ready (a.map Instruction.anchor) := by
  refine h.of_anchor ?_
  intro I hi
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hi
  rw [Instruction.anchor_anchor]
  exact List.mem_map_of_mem hJ

/-- Reversing an entire comparison ledger needs no new installations. -/
def Instruction.reverse (I : Instruction α ι) :=
  I.reorder I.newOrder I.old I.stable.symm

omit [DecidableEq α] in
@[simp] theorem Instruction.anchor_reverse (I : Instruction α ι) :
    I.reverse.anchor = I.anchor := I.anchor_reorder I.perm I.stable.symm

theorem Ledger.reverse (h : Ledger A P u v a) :
    Ledger A P v u (a.map Instruction.reverse) := by
  refine ⟨h.perm.symm,?_,?_,?_⟩
  · intro I hi
    obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hi
    exact h.prefixSet J hJ
  · intro F
    have hr (I : Instruction α ι) : I.reverse.diff A F = -I.diff A F := by
      simp only [Instruction.reverse,Instruction.reorder,Instruction.diff,neg_sub]
    rw [List.map_map]
    simp only [Function.comp_def,hr]
    rw [← neg_sub (scan A F P v) _,← h.difference F]
    clear h
    induction a with
    | nil => simp
    | cons I a ih => simp [ih,add_comm]
  · intro I hi x hx
    obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hi
    exact h.perm.mem_iff.mp (h.interior J hJ (J.perm.mem_iff.mpr hx))

end SFM.BaseField
end

