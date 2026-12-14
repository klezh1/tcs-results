module

public import SFM.Pressure

/-!
# Assembling partial selections and bounding reference prices

Each index in the ordered list stands for a disjoint atom of original labels.
At every step of the binary subdivision, the two child cuts can be joined
into one whole-atom cut whose width dominates the sum of their widths.
Consequently a single cut witnesses the assembly bound, without an extra
factor for the number of atoms. The argument applies at any fixed prefix.
-/

@[expose] public section
namespace SFM.Slab
open Finset Interleave SignBase
noncomputable section

variable {α ι β : Type*} [DecidableEq α] (A : ι → Finset α)
  {f : Finset α → ℝ} {P S T U V : Finset α} {u v : List ι}

/-- A cut partitions a slab into two unions of whole atoms. -/
structure Cut (u : List ι) (S T : Finset α) : Prop where
  whole : S ∪ T = cover A u
  disjoint : Disjoint S T
  atoms : ∀ i ∈ u, A i ⊆ S ∨ A i ⊆ T

/-- An upper bound on the symmetric widths of the quotient minor. -/
def WidthLe (f : Finset α → ℝ) (P : Finset α) (u : List ι) (L : ℝ) : Prop :=
  ∀ S T, Cut A u S T → mass f P S T ≤ L

theorem trivial_cut (u : List ι) : Cut A u (cover A u) ∅ :=
  ⟨union_empty _, disjoint_empty_right _, fun _ hi => .inl (atom_subset_cover A hi)⟩

theorem width_nonneg {L : ℝ} (h : WidthLe A f P u L) : 0 ≤ L := by
  simpa using h _ _ (trivial_cut A u)

theorem split_cut (hd : Disjoint (cover A u) (cover A v)) :
    Cut A (u ++ v) (cover A u) (cover A v) :=
  ⟨(cover_append A u v).symm, hd, fun _ hi =>
    (List.mem_append.mp hi).imp (atom_subset_cover A) (atom_subset_cover A)⟩

theorem join_cut (hs : Cut A u S T) (ht : Cut A v U V)
    (hd : Disjoint (cover A u) (cover A v)) : Cut A (u ++ v) (S ∪ U) (T ∪ V) := by
  rw [← hs.whole, ← ht.whole, disjoint_union_left, disjoint_union_right,
    disjoint_union_right] at hd
  refine ⟨?_, ?_, ?_⟩
  · rw [union_union_union_comm, hs.whole, ht.whole, cover_append]
  · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hs.disjoint, hd.1.2⟩,
      disjoint_union_right.mpr ⟨hd.2.1.symm, ht.disjoint⟩⟩
  · intro i hi
    rcases List.mem_append.mp hi with hu | hv
    · exact (hs.atoms i hu).imp (fun h => h.trans subset_union_left)
        (fun h => h.trans subset_union_left)
    · exact (ht.atoms i hv).imp (fun h => h.trans subset_union_right)
        (fun h => h.trans subset_union_right)

/-- The cross terms in the width of the joined cut are nonnegative. -/
theorem join_width (hf : IsSubmodular f) (P : Finset α)
    (hs : Cut A u S T) (ht : Cut A v U V) (hd : Disjoint (cover A u) (cover A v)) :
    mass f P S T + mass f (P ∪ cover A u) U V ≤ mass f P (S ∪ U) (T ∪ V) := by
  rw [← hs.whole, ← ht.whole, disjoint_union_left, disjoint_union_right,
    disjoint_union_right] at hd
  rw [mass_union_left, mass_union_right, mass_union_right, union_assoc P S T, hs.whole]
  linarith only [mass_nonneg hf (P ∪ T) hd.1.2, mass_nonneg hf (P ∪ S) hd.2.1.symm]

theorem split_cost (hf : IsSubmodular f) (X P : Finset α)
    (hd : Disjoint (cover A u) (cover A v)) :
    localSlack A f X P (u ++ v) ≤
      localSlack A f X P u + localSlack A f X (P ∪ cover A u) v +
        mass f P (cover A u) (cover A v) := by
  rw [localSlack_append]
  apply add_le_add le_rfl
  apply (mass_mono_right hf _ hd inter_subset_right).trans
  have he := mass_union_left f P (X ∩ cover A u) (cover A u) (cover A v)
  rw [union_eq_right.mpr inter_subset_right] at he
  exact (le_add_of_nonneg_left (mass_nonneg hf P (hd.mono_left inter_subset_right))).trans he.ge

/-- Divide the list just after the first `2^d` atoms. A larger of two cuts
witnesses the next bound, one from the split and one from the two children. -/
theorem assembly_witness (hf : IsSubmodular f) (X P : Finset α) (d : ℕ)
    (hlen : u.length ≤ 2 ^ d) (hu : u.Pairwise fun i j => Disjoint (A i) (A j)) :
    ∃ S T, Cut A u S T ∧ localSlack A f X P u ≤ (d : ℝ) * mass f P S T := by
  induction d generalizing u P with
  | zero =>
    refine ⟨_, _, trivial_cut A u, ?_⟩
    cases u with
    | nil => simp
    | cons i l =>
      have hl : l = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      simp [hl]
  | succ d ih =>
    let v := u.take (2 ^ d)
    let w := u.drop (2 ^ d)
    have he : v ++ w = u := List.take_append_drop _ _
    have hv : v.length ≤ 2 ^ d := by unfold v; rw [List.length_take]; exact min_le_left _ _
    have hw : w.length ≤ 2 ^ d := by
      rw [pow_succ] at hlen
      unfold w
      rw [List.length_drop]
      omega
    rw [← he, List.pairwise_append] at hu
    have hd := disjoint_cover A hu.2.2
    obtain ⟨S, T, hs, hL⟩ := ih P hv hu.1
    obtain ⟨U, V, ht, hR⟩ := ih (P ∪ cover A v) hw hu.2.1
    have hc := mul_le_mul_of_nonneg_left (join_width A hf P hs ht hd) (Nat.cast_nonneg d)
    have hcost := split_cost A hf X P hd
    rw [← he, Nat.cast_succ]
    rcases le_total (mass f P (cover A v) (cover A w)) (mass f P (S ∪ U) (T ∪ V)) with h | h
    · exact ⟨_, _, join_cut A hs ht hd, by linarith only [hL, hR, hc, hcost, h]⟩
    · exact ⟨_, _, split_cut A hd, by
        linarith only [hL, hR, hc, hcost, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)]⟩

/-- The cost of arbitrary partial selections, using a height large enough for the list. -/
theorem assembly (hf : IsSubmodular f) (X : Finset α) {d : ℕ} {L : ℝ}
    (hlen : u.length ≤ 2 ^ d) (hu : u.Pairwise fun i j => Disjoint (A i) (A j))
    (hw : WidthLe A f P u L) : 0 ≤ localSlack A f X P u ∧ localSlack A f X P u ≤ d * L := by
  obtain ⟨S, T, hc, h⟩ := assembly_witness A hf X P d hlen hu
  exact ⟨localSlack_nonneg A hf X P hu,
    h.trans (mul_le_mul_of_nonneg_left (hw S T hc) (Nat.cast_nonneg d))⟩

theorem assembly_clog (hf : IsSubmodular f) (X : Finset α) {L : ℝ}
    (hu : u.Pairwise fun i j => Disjoint (A i) (A j)) (hw : WidthLe A f P u L) :
    localSlack A f X P u ≤ (Nat.clog 2 u.length : ℝ) * L :=
  (assembly A hf X (Nat.le_pow_clog (by decide) _) hu hw).2

/-! ## Actual atom prices -/

/-- Identify each atom with its own finite type. -/
def inclusion (C : Finset α) : C ↪ α := Function.Embedding.subtype (· ∈ C)

omit [DecidableEq α] in
theorem map_inclusion_subset (C : Finset α) (T : Finset C) :
    T.map (inclusion C) ⊆ C := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := mem_map.mp hx
  exact y.property

omit [DecidableEq α] in
@[simp] theorem map_inclusion_univ (C : Finset α) : univ.map (inclusion C) = C := by
  apply Subset.antisymm (map_inclusion_subset C univ)
  exact fun x hx => mem_map.mpr ⟨⟨x, hx⟩, mem_univ _, rfl⟩

def atomMin (f : Finset α → ℝ) (P : Finset α) (i : ι) : ℝ :=
  minValue (minor (inclusion (A i)) f P)

/-- The slab minimum includes the offset at the preceding set. -/
def slabMin (f : Finset α → ℝ) (P : Finset α) (u : List ι) : ℝ :=
  lower (fun Z => f (P ∪ Z)) (cover A u)

theorem slabMin_le (f : Finset α → ℝ) (P X : Finset α) (u : List ι) :
    slabMin A f P u ≤ f (P ∪ (X ∩ cover A u)) :=
  lower_le _ inter_subset_right

theorem le_slabMin {X : Finset α} (hx : IsMinimizer f X) (P : Finset α) (u : List ι) :
    f X ≤ slabMin A f P u := by
  obtain ⟨Z, _, hz⟩ := exists_lower (fun T => f (P ∪ T)) (cover A u)
  exact (hx _).trans hz.ge

theorem head_disjoint {i : ι} (h : ∀ j ∈ u, Disjoint (A i) (A j)) :
    Disjoint (A i) (cover A u) := by
  have hd : Disjoint (cover A [i]) (cover A u) :=
    disjoint_cover A fun k hk => by rw [List.mem_singleton.mp hk]; exact h
  simpa [cover] using hd

/-- One individual set realizes a minimizing selection at every full atom prefix. -/
theorem simultaneous_minima (f : Finset α → ℝ) (P : Finset α)
    (hu : u.Pairwise fun i j => Disjoint (A i) (A j)) :
    ∃ X ⊆ cover A u, scan A (selectedPrice A f X) P u = scan A (atomMin A f) P u := by
  induction u generalizing P with
  | nil => exact ⟨∅, empty_subset _, rfl⟩
  | cons i u ih =>
    obtain ⟨hi, hu⟩ := List.pairwise_cons.mp hu
    obtain ⟨T, hT⟩ := exists_minValue (minor (inclusion (A i)) f P)
    let Z := T.map (inclusion (A i))
    have hz : Z ⊆ A i := map_inclusion_subset _ _
    obtain ⟨Y, hy, he⟩ := ih (P ∪ A i) hu
    have hd : Disjoint Y (A i) := ((head_disjoint A hi).mono_right hy).symm
    have ha : (Z ∪ Y) ∩ A i = Z := by
      rw [union_inter_distrib_right, inter_eq_left.mpr hz,
        disjoint_iff_inter_eq_empty.mp hd, union_empty]
    have htail : scan A (selectedPrice A f (Z ∪ Y)) (P ∪ A i) u =
        scan A (selectedPrice A f Y) (P ∪ A i) u := by
      refine scan_congr A _ fun Q j hj => ?_
      have hdis := (hi j hj).mono_left hz
      rw [selectedPrice, selectedPrice, union_inter_distrib_right,
        disjoint_iff_inter_eq_empty.mp hdis, empty_union]
    refine ⟨Z ∪ Y, union_subset_union hz hy, ?_⟩
    rw [scan, scan, htail, he, selectedPrice, ha]
    exact congrArg (· + _) hT.symm

/-- Assembly applied specifically to the independently attained atom minima. -/
theorem slabMin_le_sum (hf : IsSubmodular f) {d : ℕ} {L : ℝ}
    (hlen : u.length ≤ 2 ^ d) (hu : u.Pairwise fun i j => Disjoint (A i) (A j))
    (hw : WidthLe A f P u L) :
    slabMin A f P u ≤ f P + scan A (atomMin A f) P u + d * L := by
  obtain ⟨X, _, hx⟩ := simultaneous_minima A f P hu
  have h := (assembly A hf X hlen hu hw).2
  rw [localSlack, hx] at h
  linarith only [slabMin_le A f P X u, h]

variable [LinearOrder β] (r : α ↪ β) {b : α → ℝ}

def atomBase (f : Finset α → ℝ) (P C : Finset α) : C → ℝ :=
  canonical ((inclusion C).trans r) (minor (inclusion C) f P)

/-- Actual prices on original labels agree with the specified sign base of
each atom, taken at its full preceding set. -/
def IsLift (f : Finset α → ℝ) (b : α → ℝ) (P : Finset α) : List ι → Prop
  | [] => True
  | i :: v => (∀ x : A i, b x = atomBase r f P (A i) x) ∧ IsLift f b (P ∪ A i) v

theorem lift_congr {b' : α → ℝ} (hb : IsLift A r f b P u)
    (he : ∀ x ∈ cover A u, b' x = b x) : IsLift A r f b' P u := by
  induction u generalizing P with
  | nil => trivial
  | cons i u ih =>
    rw [IsLift] at hb ⊢
    exact ⟨fun x => (he x (mem_union_left _ x.property)).trans (hb.1 x),
      ih hb.2 (fun x hx => he x (mem_union_right _ hx))⟩

theorem exists_lift (f : Finset α → ℝ) (P : Finset α)
    (hu : u.Pairwise fun i j => Disjoint (A i) (A j)) :
    ∃ b, IsLift A r f b P u := by
  induction u generalizing P with
  | nil => exact ⟨fun _ => 0, trivial⟩
  | cons i u ih =>
    obtain ⟨hi, hu⟩ := List.pairwise_cons.mp hu
    obtain ⟨b, hb⟩ := ih (P ∪ A i) hu
    let b' := fun x => if hx : x ∈ A i then atomBase r f P (A i) ⟨x, hx⟩ else b x
    refine ⟨b', fun x => ?_, lift_congr A r hb ?_⟩
    · simp only [b', dite_eq_left x.property]
    · intro x hx
      exact dite_eq_right (disjoint_left.mp (head_disjoint A hi).symm hx)

theorem lift_append (f : Finset α → ℝ) (b : α → ℝ) (P : Finset α) (u v : List ι) :
    IsLift A r f b P (u ++ v) ↔
      IsLift A r f b P u ∧ IsLift A r f b (P ∪ cover A u) v := by
  induction u generalizing P with
  | nil => simp [IsLift, cover]
  | cons i u ih => simp only [List.cons_append, IsLift, ih, cover, union_assoc, and_assoc]

theorem atomBase_total (hf : IsSubmodular f) (P C : Finset α)
    (hb : ∀ x : C, b x = atomBase r f P C x) :
    ∑ x ∈ C, b x = f (P ∪ C) - f P := by
  have he := (isBase_minor ((inclusion C).trans r) (inclusion C) hf P).2
  rw [minor, map_inclusion_univ] at he
  rw [← sum_coe_sort]
  exact (sum_congr rfl fun x _ => hb x).trans he

theorem atomBase_norm (hf : IsSubmodular f) (P C : Finset α)
    (hb : ∀ x : C, b x = atomBase r f P C x) :
    ∑ x ∈ C, |b x| = f (P ∪ C) - f P - 2 * minValue (minor (inclusion C) f P) := by
  let R := (inclusion C).trans r
  have hs := minor_submodular (inclusion C) hf P
  have hn := negative_mass R hs (minor_empty _ _ _)
  have hp := positive_mass R hs
  rw [show minor (inclusion C) f P univ = f (P ∪ C) - f P by
    rw [minor, map_inclusion_univ]] at hp
  have ha (a : ℝ) : |a| = max (-a) 0 + max a 0 := by
    rcases le_total a 0 with h | h
    · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h), max_eq_right h, add_zero]
    · rw [abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h), max_eq_left h, zero_add]
  rw [← sum_coe_sort C (fun x => |b x|)]
  simp only [hb, atomBase, ha, sum_add_distrib]
  rw [hn, hp]
  ring

theorem lift_dominated (hf : IsSubmodular f) (hb : IsLift A r f b P u) :
    Pressure.DominatedLift A f b P u := by
  induction u generalizing P with
  | nil => trivial
  | cons i u ih =>
    rw [IsLift] at hb
    refine ⟨fun T ht => ?_, ih hb.2⟩
    let S := T.subtype (· ∈ A i)
    have hS : S.map (inclusion (A i)) = T := by
      rw [inclusion, subtype_map, filter_eq_self.mpr ht]
    have h := (isBase_minor ((inclusion (A i)).trans r) (inclusion (A i)) hf P).1 S
    rw [minor, hS] at h
    refine le_trans (le_of_eq ?_) h
    exact (congrArg (fun Y => ∑ x ∈ Y, b x) hS.symm).trans
      (sum_subtype_map_embedding (fun x _ => hb.1 x))

theorem lift_total (hf : IsSubmodular f) (hu : u.Pairwise fun i j => Disjoint (A i) (A j))
    (hb : IsLift A r f b P u) : ∑ x ∈ cover A u, b x = f (P ∪ cover A u) - f P := by
  induction u generalizing P with
  | nil => simp [cover]
  | cons i u ih =>
    obtain ⟨hi, hu⟩ := List.pairwise_cons.mp hu
    rw [IsLift] at hb
    rw [cover, sum_union (head_disjoint A hi), atomBase_total r hf _ _ hb.1, ih hu hb.2,
      union_assoc]
    ring

theorem lift_isBase [Fintype α] (hf : IsSubmodular f) (h0 : f ∅ = 0)
    (hu : u.Pairwise fun i j => Disjoint (A i) (A j)) (hc : cover A u = univ)
    (hb : IsLift A r f b ∅ u) : IsBase f b := by
  refine ⟨fun X => ?_, ?_⟩
  · have he := Pressure.lift_le_selected A X hu (lift_dominated A r hf hb)
    have hs := localSlack_nonneg A hf X ∅ hu
    rw [hc, inter_univ] at he
    rw [localSlack, hc, inter_univ, empty_union, h0, sub_zero] at hs
    exact he.trans (sub_nonneg.mp hs)
  · simpa [hc, h0] using lift_total A r hf hu hb

def norm (b : α → ℝ) (S : Finset α) : ℝ := ∑ x ∈ S, |b x|

theorem lift_norm_eq (hf : IsSubmodular f) (hu : u.Pairwise fun i j => Disjoint (A i) (A j))
    (hb : IsLift A r f b P u) :
    norm b (cover A u) = f (P ∪ cover A u) - f P - 2 * scan A (atomMin A f) P u := by
  unfold norm
  induction u generalizing P with
  | nil => simp [cover, scan]
  | cons i u ih =>
    obtain ⟨hi, hu⟩ := List.pairwise_cons.mp hu
    rw [IsLift] at hb
    rw [cover, sum_union (head_disjoint A hi), atomBase_norm r hf _ _ hb.1, ih hu hb.2,
      union_assoc, scan, atomMin]
    ring

/-- The measured part of the reference-slab bound. -/
def cap (f : Finset α → ℝ) (P : Finset α) (u : List ι) (U : ℝ) (d : ℕ) (L : ℝ) : ℝ :=
  f P + f (P ∪ cover A u) - 2 * U + 2 * d * L

/-- Reference norm bound from actual sign bases, whole-atom cut widths, and
the number of levels in the balanced subdivision. -/
theorem reference_norm (hf : IsSubmodular f) {d : ℕ} {L : ℝ}
    (hlen : u.length ≤ 2 ^ d) (hu : u.Pairwise fun i j => Disjoint (A i) (A j))
    (hw : WidthLe A f P u L) (hb : IsLift A r f b P u) (U : ℝ) :
    norm b (cover A u) ≤ cap A f P u U d L + 2 * max (U - slabMin A f P u) 0 := by
  rw [lift_norm_eq A r hf hu hb, cap]
  linarith only [slabMin_le_sum A hf hlen hu hw, le_max_left (U - slabMin A f P u) 0]

end
end SFM.Slab
