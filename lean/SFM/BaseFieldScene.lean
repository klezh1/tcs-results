module

public import SFM.BaseFieldLedger
public import SFM.BaseFieldSerial
public import SFM.BaseFieldFloor
public import SFM.FiniteMenuCapped
import Mathlib.Tactic.Positivity

/-!
# Public data for a single ordering trial

The score domain may be the subtype of atoms in one enlarged window.
Only the currently present labels must be separated from one another
in the payment metric. The finite numerator stock for the board heights
uses the physical ground size throughout.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Interleave PriceTransport Slots
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]

structure Scene (α ι B Z : Type) [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z] where
  atom : ι → Finset α
  disjoint : ∀ i j, i ≠ j → Disjoint (atom i) (atom j)
  label : ι → B
  q : B → ℝ
  z : Z → B → ℝ
  D : B → B → ℝ
  metric : Layers.IsPseudometric D
  C : ℝ
  one : 1 ≤ C
  separates : ∀ i j, ∃ w, D i j ≤ C * |z w i - z w j|
  lip : ∀ i j, |q i - q j| ≤ 16 * D i j
  F : Finset B
  G : Finset B
  N : ℕ
  a : ℝ
  b : ℝ
  u : ℝ
  h : ℝ
  tracks : Tracks N a b u q z
  pitch : u ≤ h
  span : ∀ i j, q i - q j ≤ 2*h
  n : ℕ
  size : 0 < n
  depth : ℕ
  levels : 0 < depth
  depth_le : depth ≤ n^64
  d : ℝ
  floor : 0 < d
  lower : 1 / (n:ℝ)^3 ≤ d/2
  upper : max (C*u) (d/2) ≤ (n:ℝ)
  aspect : ∀ i j, D i j + 2 * (C*u) ≤ 2^depth * max (C*u) (d/2)
  tie_aspect : ∀ i j, D i j ≤ 2^depth * (d/2)

namespace Scene

variable (R : Scene α ι B Z) {P : Finset α} {l l' : List ι}

def cost (i j : ι) := R.D (R.label i) (R.label j)

def key := Slots.key R.N R.b R.u R.q R.z R.F R.G ∘ R.label

def keys := Slots.keys R.N R.b R.u R.q R.z R.F R.G

def sorted (l : List ι) := Runs.order R.key R.keys l

def Y := Slots.priority R.N R.b R.u R.h R.q R.z R.F R.G

def score (f : Finset α → ℝ) (P : Finset α) (l : List ι) :=
  priceScan R.atom R.label f P R.q l

def residual (f : Finset α → ℝ) (P : Finset α) (l : List ι) :=
  scanWeighted R.atom R.label f P R.N R.b R.u R.h R.q R.z R.F R.G l

def K := PriceTransport.passes R.n R.depth

def coefficient := 8 * (R.K:ℝ) * pairFactor Z R.C * (1 + 8 * mult Z)

def errors := max (R.C*R.u) (R.d/2)

theorem effective : 0 < R.C * R.u :=
  mul_pos (zero_lt_one.trans_le R.one) R.tracks.positive

theorem coefficient_nn : 0 ≤ R.coefficient := by
  have hm : 0 ≤ mult Z := Nat.cast_nonneg _
  have hp := factor_nonneg (Z := Z) R.one
  unfold coefficient
  positivity

theorem sorted_perm (l : List ι) : l.Perm (R.sorted l) :=
  (Runs.order_perm R.key (sort_nodup _ _) l (fun i _ => keys_mem (R.label i))).symm

theorem sorted_order (l : List ι) :
    (R.sorted l).Pairwise (fun i j => R.key j ≤ R.key i) :=
  Runs.order_sorted _ keys_ordered _

theorem key_count [Nonempty Z] :
    (R.keys.length : ℝ) ≤ 28 * mult Z * (R.h/R.u) :=
  R.tracks.key_bound _ _ R.pitch R.span

theorem passes_le {j : ℕ} (hj : j ≤ R.n) :
    PriceTransport.passes j R.depth ≤ R.K :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.clog_mono_right 2 hj)) 3)

/-- A consecutive part of the original window, after fixing its prefix. -/
structure Segment (P : Finset α) (l : List ι) : Prop where
  nodup : l.Nodup
  before : Disjoint P (cover R.atom l)
  size : l.length ≤ R.n
  separate : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → R.d ≤ R.cost i j

variable {R}

namespace Segment
theorem perm (h : R.Segment P l) (hp : l.Perm l') : R.Segment P l' :=
  ⟨hp.nodup h.nodup, by rw [← Path.cover_perm R.atom hp]; exact h.before,
    hp.length_eq.symm.le.trans h.size,
    fun i hi j hj => h.separate i (hp.mem_iff.mpr hi) j (hp.mem_iff.mpr hj)⟩

theorem pairs (h : R.Segment P l) :
    l.Pairwise (fun i j => Disjoint (R.atom i) (R.atom j)) :=
  nodup_cover R.atom R.disjoint h.nodup

theorem split (h : R.Segment P (l ++ l')) :
    R.Segment P l ∧ R.Segment (P ∪ cover R.atom l) l' ∧
      Disjoint (cover R.atom l) (cover R.atom l') := by
  have hc := disjoint_cover R.atom (List.pairwise_append.mp h.pairs).2.2
  obtain ⟨hn,hn',_⟩ := List.nodup_append.mp h.nodup
  have hb := h.before
  rw [cover_append,disjoint_union_right] at hb
  have hl := h.size
  rw [List.length_append] at hl
  exact ⟨⟨hn,hb.1,by omega,fun i hi j hj => h.separate i (List.mem_append_left _ hi)
    j (List.mem_append_left _ hj)⟩,⟨hn',disjoint_union_left.mpr ⟨hb.2,hc⟩,by omega,
      fun i hi j hj => h.separate i (List.mem_append_right _ hi) j (List.mem_append_right _ hj)⟩,hc⟩

theorem middle {w : List ι} (h : R.Segment P (l ++ l' ++ w)) :
    R.Segment (P ∪ cover R.atom l) l' :=
  h.split.1.split.2.1

theorem residual_nn (h : R.Segment P l) {f : Finset α → ℝ} (hf : IsSubmodular f) :
    0 ≤ R.residual f P l :=
  scanWeighted_nonneg R.atom R.label hf P h.pairs R.tracks.positive.le
    (R.tracks.positive.le.trans R.pitch)

theorem append_bound (h : R.Segment P (l ++ l')) {f : Finset α → ℝ}
    (hf : IsSubmodular f) :
    R.residual f P l + R.residual f (P ∪ cover R.atom l) l' ≤ R.residual f P (l ++ l') :=
  scanWeighted_append R.atom R.label hf P h.split.2.2 R.tracks.positive.le
    (R.tracks.positive.le.trans R.pitch)

end Segment

/-- Public execution constraints, including the finite radius stock. -/
def Ready (R : Scene α ι B Z) (a : List (Instruction α ι)) :=
  Usable R.atom R.cost R.d R.K a ∧ ∀ I ∈ a, I.Capped R.n ∧ Fintype.card I.X ≤ R.n

namespace Ready
theorem empty : R.Ready [] := ⟨by simp [Usable],by simp⟩

theorem append {a b : List (Instruction α ι)} (h : R.Ready a) (k : R.Ready b) :
    R.Ready (a ++ b) :=
  ⟨h.1.append k.1,fun I hI => (List.mem_append.mp hI).elim (h.2 I) (k.2 I)⟩
end Ready

end Scene
end
end SFM.BaseField
