module
public import SFM.PermutationPressure
public import SFM.Anchor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Assembling the finite permutation test

The recorded probe is a finite channel after the two independent tapes
have been chosen. Only positive-probability records and compatible worlds
are included in its posterior. The upper argument works at fixed input,
before conditioning. The lower argument works after conditioning, using
the same recording law at all scales.

The assumptions separate the local order budget, the observed marginal law
of the sample, and the posterior estimates. In particular the record may
contain extra signs and intermediate outcomes of the ratio coins.
-/

@[expose] public section

noncomputable section

namespace SFM.PressureAssembly

open Finset Interleave Clock Pressure PermutationClock SampleGrid

/-! ## Finite observation and change of conditioning -/

variable {Ω T U Y : Type*} [Fintype Ω] [Fintype T] [Fintype U] [Fintype Y]

/-- `chance t u o y` is the probability of recording `y` on input `o` and
given public orders `t,u`. -/
structure Channel (Ω T U Y : Type*) [Fintype Ω] [Fintype Y] where
  prior : Ω → ℝ
  nonneg : ∀ o, 0 ≤ prior o
  total : ∑ o, prior o = 1
  chance : T → U → Ω → Y → ℝ
  valid : ∀ t u o y, 0 ≤ chance t u o y
  full : ∀ t u o, ∑ y, chance t u o y = 1

namespace Channel

variable (C : Channel Ω T U Y)

/-- Unnormalized by the common number of tapes. -/
def joint (y : Y) (o : Ω) : ℝ := C.prior o * ∑ t, ∑ u, C.chance t u o y

def weight (y : Y) : ℝ := ∑ o, C.joint y o

def live : Finset Y := univ.filter fun y ↦ 0 < C.weight y

def possible (y : Y) : Finset Ω := univ.filter fun o ↦ 0 < C.joint y o

def records (y : Y) : ℝ := C.weight y / ((Fintype.card T : ℝ) * Fintype.card U)

def posterior (y : Y) (o : Ω) : ℝ := C.joint y o / C.weight y

/-- Expected value given an observed record. The statistic may depend on the
hidden world as well as the recorded fields. -/
def conditional (Z : Ω → Y → ℝ) (y : Y) : ℝ :=
  ∑ o ∈ C.possible y, C.posterior y o * Z o y

def priorMean (Z : Ω → ℝ) : ℝ := ∑ o, C.prior o * Z o

def mean (Z : Y → ℝ) : ℝ := ∑ y ∈ C.live, C.records y * Z y

theorem joint_nonneg (y : Y) (o : Ω) : 0 ≤ C.joint y o :=
  mul_nonneg (C.nonneg o) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ C.valid _ _ _ _)

theorem weight_nonneg (y : Y) : 0 ≤ C.weight y := sum_nonneg fun o _ ↦ C.joint_nonneg y o

theorem records_nonneg (y : Y) : 0 ≤ C.records y :=
  div_nonneg (C.weight_nonneg _) (by positivity)

theorem posterior_nonneg (y : Y) (o : Ω) : 0 ≤ C.posterior y o :=
  div_nonneg (C.joint_nonneg _ _) (C.weight_nonneg _)

theorem conditional_weight (Z : Ω → Y → ℝ) (y : Y) :
    C.weight y * C.conditional Z y = ∑ o, C.joint y o * Z o y := by
  unfold conditional possible
  rw [mul_sum, sum_filter]
  refine sum_congr rfl ?_
  intro o _
  split
  · rename_i ho
    have hp : 0 < C.weight y :=
      lt_of_lt_of_le ho (single_le_sum (f := C.joint y) (fun _ _ ↦ C.joint_nonneg _ _) (mem_univ o))
    rw [posterior, ← mul_assoc, mul_div_cancel₀ _ hp.ne']
  · rename_i ho
    rw [le_antisymm (le_of_not_gt ho) (C.joint_nonneg y o), zero_mul]

theorem posterior_total {y : Y} (hy : y ∈ C.live) :
    ∑ o ∈ C.possible y, C.posterior y o = 1 := by
  have h := C.conditional_weight (fun _ _ ↦ 1) y
  simp only [conditional, mul_one] at h
  have hn := (mem_filter.mp hy).2.ne'
  exact mul_left_cancel₀ hn (h.trans (show (∑ o, C.joint y o) = C.weight y * 1 by rw [mul_one]; rfl))

variable [Nonempty T] [Nonempty U]

theorem records_scaled (Z : Y → ℝ) :
    (Fintype.card T : ℝ) * Fintype.card U * C.mean Z = ∑ y, C.weight y * Z y := by
  unfold mean live
  rw [mul_sum, sum_filter]
  refine sum_congr rfl ?_
  intro y _
  split
  · have hp : 0 < (Fintype.card T : ℝ) * Fintype.card U := by positivity
    rw [records, ← mul_assoc, mul_div_cancel₀ _ hp.ne']
  · rename_i hy
    rw [le_antisymm (le_of_not_gt hy) (C.weight_nonneg y), zero_mul]

theorem disintegrate (Z : Ω → Y → ℝ) :
    (Fintype.card T : ℝ) * Fintype.card U * C.mean (C.conditional Z) =
      ∑ t, ∑ u, ∑ o, C.prior o * ∑ y, C.chance t u o y * Z o y := by
  rw [records_scaled]
  simp_rw [conditional_weight, joint, mul_assoc, sum_mul, mul_sum]
  simp_rw [sum_comm (s := univ (α := Y)) (t := univ (α := Ω)),
    sum_comm (s := univ (α := Y)) (t := univ (α := T)),
    sum_comm (s := univ (α := Y)) (t := univ (α := U)),
    sum_comm (s := univ (α := Ω)) (t := univ (α := T)),
    sum_comm (s := univ (α := Ω)) (t := univ (α := U))]
theorem records_total : ∑ y ∈ C.live, C.records y = 1 := by
  have ht := C.disintegrate (fun _ _ ↦ 1)
  have he : C.mean (C.conditional (fun _ _ ↦ 1)) = ∑ y ∈ C.live, C.records y := by
    refine sum_congr rfl ?_
    intro y hy
    simp only [conditional, mul_one, C.posterior_total hy]
  rw [he] at ht
  simp only [mul_one, full, total, sum_const, card_univ, nsmul_eq_mul] at ht
  exact mul_left_cancel₀ (show (Fintype.card T : ℝ) * Fintype.card U ≠ 0 by positivity)
    (ht.trans (by ring))

/-- Convert two bounds on the separate permutation sums into the bound on
the conditional statistic. The proxy cost is paid once for both orientations. -/
theorem upper (m : Ω → ℝ) (Z : Ω → Y → ℝ) (left right : T → U → Ω → ℝ)
    {ε L R : ℝ} (hosc : ∀ o u, |m u - m o| ≤ ε) (hz : ∀ o y, |Z o y| ≤ 2)
    (hid : ∀ t u o, m o * (∑ y, C.chance t u o y * Z o y) = left t u o + right t u o)
    (hl : ∀ u, ∑ t, ∑ o, C.prior o * left t u o ≤ (Fintype.card T : ℝ) * L)
    (hr : ∀ t, ∑ u, ∑ o, C.prior o * right t u o ≤ (Fintype.card U : ℝ) * R) :
    C.priorMean m * C.mean (C.conditional Z) ≤ L + R + 2 * ε := by
  have h := combine_orientations univ (fun o _ ↦ C.nonneg o) C.total (fun o _ u _ ↦ hosc o u)
    left right (fun t u o ↦ ∑ y, C.chance t u o y * Z o y)
    (fun t u o _ ↦ average_abs univ (fun _ _ ↦ C.valid t u o _) (C.full t u o) (fun y _ ↦ hz o y))
    (fun t u o _ ↦ hid t u o) hl hr
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card T : ℝ) * Fintype.card U by positivity)
  rw [mul_left_comm _ (C.priorMean m), C.disintegrate]
  exact h

end Channel

/-! ## Fixed geometry, hidden tables and deterministic settings -/

variable {α ι κ γ : Type*} [DecidableEq α] [Fintype κ] [DecidableEq κ]
  [Fintype γ] [DecidableEq γ]

/-- Data common to the two orientations. The factors `q` include the
activation probabilities divided by the input's scale. -/
structure Tables (Ω α ι κ : Type*) [DecidableEq α] where
  atom : ι → Finset α
  f : Ω → Finset α → ℝ
  submodular : ∀ o, IsSubmodular (f o)
  X : Ω → Finset α
  pre : κ → Finset α
  q : κ → Ω → ℝ
  nonneg : ∀ k o, 0 ≤ q k o
  H : κ → Ω → ℝ

def Tables.volume (F : Tables Ω α ι κ) (o : Ω) : ℝ := ∑ k, F.H k o

/-- Public groups on one side. Every tile can read its assigned anchor from
any atom in it. Anchors are distinct within a group. -/
structure Side (α ι κ γ : Type*) [Fintype κ] where
  size : γ → ℕ
  tilesOf : (i : γ) → Fin (size i + 1) → List ι
  window : γ → κ
  groups : κ → List γ
  grouped : ListsGroups univ window groups
  anchor : List ι → α
  point : ι → α
  consistent : ∀ k π, ∀ w ∈ schedule size tilesOf π (groups k), ∀ i ∈ w, point i = anchor w
  injective : ∀ i, Function.Injective fun j ↦ anchor (tilesOf i j)

namespace Side

variable (s : Side α ι κ γ)

/-- Orders for all groups on this side. -/
abbrev Draw := Tape s.size

def order (π : s.Draw) (k : κ) : List (List ι) := schedule s.size s.tilesOf π (s.groups k)

def atoms (π : s.Draw) (k : κ) : List ι := (s.order π k).flatten

/-- A coefficient vector on anchors is fixed before sampling the tapes. -/
def Bounded (z : Ω → α → ℝ) (K : ℝ) : Prop :=
  ∀ o, ∀ i, (∑ j, z o (s.anchor (s.tilesOf i j)) ^ 2) ≤ K ^ 2

omit [Fintype Ω] [DecidableEq κ] [Fintype γ] [DecidableEq γ] in
theorem of_norm {z : Ω → α → ℝ} {K : ℝ} {V : Finset α}
    (hv : ∀ i j, s.anchor (s.tilesOf i j) ∈ V) (hz : ∀ o, ∑ x ∈ V, z o x ^ 2 ≤ K ^ 2) :
    s.Bounded z K :=
  fun o i ↦ Anchor.group_norm _ (s.injective i) (hv i) (hz o)

end Side

/-- The legality and cut budget for one side when the other order `v` is
fixed. `cuts` are the actual scaled local slacks. `budget` can be obtained
by maximizing over the possible cuts of each window. -/
structure Settings (F : Tables Ω α ι κ) (s : Side α ι κ γ) (v : κ → List ι)
    (prior : Ω → ℝ) (N : ℕ) (G Λ : ℝ) where
  cuts : (i : γ) → Ω → s.Draw → Fin (s.size i + 2) → ℝ
  budget : κ → s.Draw → ℝ
  fits : ∀ k o π, Fits F.atom s.size s.tilesOf (F.f o) (F.X o) (F.pre k) [] [] (v k)
    (F.q k o) π (s.groups k) (fun i ↦ cuts i o π)
  opposite : ∀ k, (v k).Pairwise (fun i j ↦ Disjoint (F.atom i) (F.atom j))
  moving : ∀ k π, (s.atoms π k).Pairwise (fun i j ↦ Disjoint (F.atom i) (F.atom j))
  disjoint : ∀ k π, Disjoint (cover F.atom (s.atoms π k)) (cover F.atom (v k))
  mass_eq : ∀ k o π, F.H k o = F.q k o *
    mass (F.f o) (F.pre k) (cover F.atom (s.atoms π k)) (cover F.atom (v k))
  groupSize : ∀ i, s.size i + 1 ≤ N
  groupCap : ∀ k, ((s.groups k).length : ℝ) ≤ G
  count : ∀ k, (s.groups k).length ≤ N
  nonneg : ∀ k π, 0 ≤ budget k π
  atCut : ∀ i π j, ∑ o, prior o * cuts i o π j ≤ budget (s.window i) π
  allWindows : ∀ π, ∑ k, budget k π ≤ Λ

/-- The signed grid sum in one orientation. -/
def charge (F : Tables Ω α ι κ) (s : Side α ι κ γ) (z : Ω → α → ℝ)
    (v : κ → List ι) (π : s.Draw) (o : Ω) : ℝ :=
  ∑ k, F.q k o * weighted F.atom (F.f o) (F.X o) (F.pre k) (v k)
    (fun w ↦ z o (s.anchor w)) (s.order π k)

variable {N : ℕ} {G Λ K : ℝ}

theorem settings_bound {F : Tables Ω α ι κ} {s : Side α ι κ γ}
    {v : κ → List ι} {p : Ω → ℝ} (hp : ∀ o, 0 ≤ p o)
    (h : Settings F s v p N G Λ) (hN : 0 < N) (hG : 0 ≤ G) (hK : 0 < K)
    {z : Ω → α → ℝ} (hz : ∀ o x, |z o x| ≤ 1) (hb : s.Bounded z K) :
    (∑ π, ∑ o, p o * charge F s z v π o) ≤ (Fintype.card s.Draw : ℝ) *
      (groupFactor N K * (G * Λ) + (∑ o, p o * F.volume o) / (N : ℝ) ^ 89) :=
  scheduled_joint_bound F.atom s.size s.tilesOf univ p (fun o _ ↦ hp o) F.f
    (fun o _ ↦ F.submodular o) F.X univ s.window s.groups s.grouped F.pre v F.q
    (fun k _ o _ ↦ F.nonneg k o) (fun _ o w ↦ z o (s.anchor w)) F.H h.budget h.cuts
    (fun k _ o _ ↦ h.fits k o) (fun k _ ↦ h.opposite k) (fun k _ ↦ h.moving k)
    (fun k _ ↦ h.disjoint k) (fun k _ o _ ↦ h.mass_eq k o) hN h.groupSize hG hK
    (fun k _ ↦ h.groupCap k) (fun k _ ↦ h.count k)
    (fun i o _ ↦ hb o i) (fun _ o _ _ ↦ hz o _) (fun k _ ↦ h.nonneg k)
    h.atCut h.allWindows

/-! ## From actual activations to the deterministic split budget -/

/-- One cut of a moving list, with the opposite order inserted as a block. -/
def inserted (v : List ι) (l r : List (List ι)) : List ι := l.flatten ++ v ++ r.flatten

/-- The true expected local bracket for one window at a fixed cut. -/
def cutCost (F : Tables Ω α ι κ) (p : Ω → ℝ) (v : κ → List ι) (k : κ)
    (l r : List (List ι)) : ℝ :=
  ∑ o, p o * (F.q k o * localSlack F.atom (F.f o) (F.X o) (F.pre k) (inserted (v k) l r))

/-- Data for a fixed tuple of deterministic insertions. The actual orders
may vary with the activation pattern. An active rectangle must occur as a
consecutive block with the indicated full prefix. Only activation marginals
and the averaged global slack bound are required. -/
structure Activation (F : Tables Ω α ι κ) (p : Ω → ℝ) (v : κ → List ι)
    (l r : κ → List (List ι)) (Λ : ℝ) where
  windows : List κ
  nodup : windows.Nodup
  full : windows.toFinset = univ
  patterns : Finset (κ → Bool)
  weight : (κ → Bool) → ℝ
  nonneg : ∀ a ∈ patterns, 0 ≤ weight a
  total : ∑ a ∈ patterns, weight a = 1
  marginal : κ → ℝ
  active : ∀ k ∈ windows, ∑ a ∈ patterns, (if a k then weight a else 0) = marginal k
  scale : Ω → ℝ
  positive : ∀ o, 0 < scale o
  factor : ∀ k o, F.q k o = marginal k / scale o
  normalized : ∀ o, F.f o ∅ = 0
  order : Ω → (κ → Bool) → κ → List ι
  lift : Ω → (κ → Bool) → α → ℝ
  blocks : ∀ o, ∀ a ∈ patterns, ∀ k ∈ windows, a k = true →
    ∃ x y : List ι, order o a k = x ++ inserted (v k) (l k) (r k) ++ y ∧
      before (fun h ↦ cover F.atom (order o a h)) windows k ∪ cover F.atom x = F.pre k
  covers : ∀ o, ∀ a ∈ patterns, F.X o ⊆ cover F.atom (windows.map (order o a)).flatten
  disjoint : ∀ o, ∀ a ∈ patterns,
    (windows.map (order o a)).flatten.Pairwise (fun i j ↦ Disjoint (F.atom i) (F.atom j))
  dominated : ∀ o, ∀ a ∈ patterns,
    DominatedLift F.atom (F.f o) (lift o a) ∅ (windows.map (order o a)).flatten
  global : ∑ o, p o * ((∑ a ∈ patterns, weight a *
    (F.f o (F.X o) - ∑ x ∈ F.X o, lift o a x)) / scale o) ≤ Λ

theorem activation_to_cuts {F : Tables Ω α ι κ} {p : Ω → ℝ} (hp : ∀ o, 0 ≤ p o)
    {v : κ → List ι} {l r : κ → List (List ι)} (h : Activation F p v l r Λ) :
    ∑ k, cutCost F p v k (l k) (r k) ≤ Λ := by
  unfold cutCost
  rw [sum_comm]
  refine le_trans (sum_le_sum ?_) h.global
  intro o _
  let D (k : κ) := localSlack F.atom (F.f o) (F.X o) (F.pre k) (inserted (v k) (l k) (r k))
  have hactual (a : κ → Bool) (ha : a ∈ h.patterns) :
      ActiveRectangles F.atom (F.f o) (F.X o) ∅ h.windows (h.order o a) a D := by
    intro k hk hactive
    obtain ⟨x, y, he, hx⟩ := h.blocks o a ha k hk hactive
    exact ⟨x, inserted (v k) (l k) (r k), y, he, by rw [empty_union, hx]⟩
  have ht := activation_budget F.atom (F.submodular o) (h.normalized o) (F.X o) h.nodup
    h.patterns h.weight h.nonneg (fun a ↦ a) h.marginal D (h.order o) (h.lift o) h.active
    hactual (h.covers o) (h.disjoint o) (h.dominated o)
  rw [h.full] at ht
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hp o)
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right ht (h.positive o).le)
  rw [div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun k _ ↦ by rw [h.factor, div_eq_mul_inv, mul_right_comm]

omit [Fintype γ] in
private theorem split_unique {l : List γ} (hl : l.Nodup) {i : γ} {u r a b : List γ}
    (h₁ : l = u ++ i :: r) (h₂ : l = a ++ i :: b) : u = a ∧ r = b := by
  have hlen {x y : List γ} (he : l = x ++ i :: y) : l.idxOf i = x.length := by
    have hnodup := hl
    rw [he, List.nodup_append] at hnodup
    have hnot : i ∉ x := fun hi ↦ hnodup.2.2 i hi i List.mem_cons_self rfl
    rw [he, List.idxOf_append_of_notMem hnot, List.idxOf_cons_self, Nat.add_zero]
  obtain ⟨hu, hr⟩ := List.append_inj (h₁.symm.trans h₂) ((hlen h₁).symm.trans (hlen h₂))
  exact ⟨hu, (List.cons.inj hr).2⟩

omit [Fintype γ] in
/-- Construct the insertion arrays and their per-window budgets. The last
hypothesis quantifies over deterministic settings and supplies the global
activation average for each. The maximizing cuts are chosen after averaging
over the inputs, so no hidden information enters their choice. -/
theorem settings_of_activations {F : Tables Ω α ι κ} {s : Side α ι κ γ}
    {p : Ω → ℝ} (hp : ∀ o, 0 ≤ p o) {v : κ → List ι}
    (hv : ∀ k, (v k).Pairwise (fun i j ↦ Disjoint (F.atom i) (F.atom j)))
    (hu : ∀ k π, (s.atoms π k).Pairwise (fun i j ↦ Disjoint (F.atom i) (F.atom j)))
    (hd : ∀ k π, Disjoint (cover F.atom (s.atoms π k)) (cover F.atom (v k)))
    (hm : ∀ k o π, F.H k o = F.q k o *
      mass (F.f o) (F.pre k) (cover F.atom (s.atoms π k)) (cover F.atom (v k)))
    (hn : ∀ i, s.size i + 1 ≤ N)
    (hg : ∀ k, ((s.groups k).length : ℝ) ≤ G) (hg' : ∀ k, (s.groups k).length ≤ N)
    (ha : ∀ π (l r : κ → List (List ι)), (∀ k, l k ++ r k = s.order π k) →
      Nonempty (Activation F p v l r Λ)) :
    Nonempty (Settings F s v p N G Λ) := by
  have hi (i : γ) : i ∈ s.groups (s.window i) :=
    ((s.grouped.2 _ (mem_univ _)).2 i).mpr rfl
  choose a b split using fun i ↦ List.append_of_mem (hi i)
  let D (i : γ) (o : Ω) (π : s.Draw) (j : Fin (s.size i + 2)) :=
    F.q (s.window i) o * slotSlack F.atom (F.f o) (F.X o) (F.pre (s.window i))
      (schedule s.size s.tilesOf π (a i)).flatten (schedule s.size s.tilesOf π (b i)).flatten
      (v (s.window i)) (s.tilesOf i) (π i) j
  choose l r he hmax using fun k π ↦ best_split (s.order π k) (cutCost F p v k)
  let B (k : κ) (π : s.Draw) := cutCost F p v k (l k π) (r k π)
  refine ⟨⟨D, B, ?_, hv, hu, hd, hm, hn, hg, hg', ?_, ?_, ?_⟩⟩
  · intro k o π i x y hx j
    have hk : s.window i = k := ((s.grouped.2 k (mem_univ _)).2 i).mp (by simp [hx])
    subst k
    obtain ⟨h₁, h₂⟩ := split_unique (s.grouped.2 _ (mem_univ _)).1 hx (split i)
    simp only [h₁, h₂, List.nil_append, List.append_nil, D]
  · intro k π
    exact sum_nonneg fun o _ ↦ mul_nonneg (hp o) (mul_nonneg (F.nonneg k o)
      (insertion_nonneg F.atom (F.submodular o) (F.X o) (F.pre k)
        (hv k) (hu k π) (hd k π) _ _ (he k π)))
  · intro i π j
    let ws := tiles (s.tilesOf i) (π i)
    let left := schedule s.size s.tilesOf π (a i) ++ ws.take j.val
    let right := ws.drop j.val ++ schedule s.size s.tilesOf π (b i)
    have hj : left ++ right = s.order π (s.window i) := by
      rw [Side.order, split]
      simp only [left, right, schedule, List.flatMap_append, List.flatMap_cons, List.append_assoc]
      rw [← List.append_assoc (ws.take j.val), List.take_append_drop]
    have hcut := hmax (s.window i) π left right hj
    simpa only [B, D, slotSlack, slotOrder, cutCost, inserted, left, right,
      List.flatten_append, List.append_assoc, ws] using hcut
  · intro π
    obtain ⟨h⟩ := ha π (fun k ↦ l k π) (fun k ↦ r k π) (fun k ↦ he k π)
    exact activation_to_cuts hp h

/-! ## The observed sample -/

variable {β : Type*} [Fintype β] [DecidableEq β] [DecidableEq ι]

/-- Fields of the record used by the test. Extra information in a full
record is allowed. -/
structure Cell (α ι κ : Type*) where
  window : κ
  pre : Finset α
  left : ι
  right : ι

def readCell (k : κ) (A : ι → Finset α) (P : Finset α) (u v : List ι)
    (g : Cell α ι κ → ℝ) : Option (ι × ι) → ℝ
  | none => 0
  | some (i, j) => g ⟨k, P ∪ before A u i ∪ before A v j, i, j⟩

/-- A legal experiment. The observation contract `recorded` fixes exactly
the marginal distribution of the cell, including the window and prefix.
It does not fix the conditional law of the hidden input given the additional
fields of the record. Both orientation budgets are for fixed opposite orders. -/
structure Probe (F : Tables Ω α ι κ) (L : Side α ι κ γ) (R : Side α ι κ β)
    (Y : Type*) [Fintype Y] (N : ℕ) (G Λ : ℝ) where
  law : Channel Ω L.Draw R.Draw Y
  cellAt : Y → Cell α ι κ
  leftSettings : ∀ u, Settings F L (R.atoms u) law.prior N G Λ
  rightSettings : ∀ t, Settings F R (L.atoms t) law.prior N G Λ
  leftDistinct : ∀ t k, (L.atoms t k).Nodup
  rightDistinct : ∀ u k, (R.atoms u k).Nodup
  volume_pos : ∀ o, 0 < F.volume o
  disjoint : ∀ y, Disjoint (F.atom (cellAt y).left) (F.atom (cellAt y).right)
  positive : ∀ y ∈ law.live, ∀ o ∈ law.possible y,
    0 < cell F.atom (F.f o) (cellAt y).pre (cellAt y).left (cellAt y).right
  recorded : ∀ t u o (g : Cell α ι κ → ℝ),
    (∑ y, law.chance t u o y * g (cellAt y)) =
      ∑ k, (F.H k o / F.volume o) *
        Program.mean (F.f o) (readCell k F.atom (F.pre k) (L.atoms t k) (R.atoms u k) g)
          (sample F.atom (F.pre k) (L.atoms t k) (R.atoms u k))

namespace Probe

variable {F : Tables Ω α ι κ} {L : Side α ι κ γ} {R : Side α ι κ β}
    (E : Probe F L R Y N G Λ)

/-- The hidden score is a test of the output, not a query made by the program. -/
def test (z z' : Ω → α → ℝ) (o : Ω) (c : Cell α ι κ) : ℝ :=
  jump F.atom (F.f o) (F.X o) c.pre c.left c.right *
    (z o (L.point c.left) - z' o (R.point c.right))

def outcome (z z' : Ω → α → ℝ) (o : Ω) (y : Y) : ℝ :=
  test (F := F) (L := L) (R := R) z z' o (E.cellAt y)

def meanMass : ℝ := E.law.priorMean F.volume

def signal (z z' : Ω → α → ℝ) (y : Y) : ℝ :=
  E.law.conditional (E.outcome z z') y

omit [DecidableEq κ] in
theorem meanMass_nonneg : 0 ≤ E.meanMass := sum_nonneg fun o _ ↦
  mul_nonneg (E.law.nonneg o) (E.volume_pos o).le

omit [DecidableEq κ] in
theorem outcome_bound {z z' : Ω → α → ℝ} (hz : ∀ o x, |z o x| ≤ 1)
    (hz' : ∀ o x, |z' o x| ≤ 1) (o : Ω) (y : Y) :
    |E.outcome z z' o y| ≤ 2 := by
  rw [outcome, test, abs_mul]
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _)
    (abs_jump_le_one F.atom (F.submodular o) _ _ (E.disjoint y))) ?_
  exact (abs_sub _ _).trans ((add_le_add (hz _ _) (hz' _ _)).trans_eq (by norm_num))

omit [DecidableEq κ] in
/-- The two orientation charges are exactly the scaled expectation for the
same recorded pair. This equality holds separately on each input and tape. -/
theorem pair_identity (z z' : Ω → α → ℝ) (t : L.Draw) (u : R.Draw) (o : Ω) :
    F.volume o * (∑ y, E.law.chance t u o y * E.outcome z z' o y) =
      charge F L z (R.atoms u) t o + charge F R z' (L.atoms t) u o := by
  unfold outcome
  rw [E.recorded, charge, charge, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl ?_
  intro k _
  have hleft := E.leftSettings u
  have he := two_sided_cell F.atom (F.submodular o) (F.X o) (F.pre k)
    (us := L.order t k) (vs := R.order u k)
    (E.leftDistinct t k) (E.rightDistinct u k) (hleft.disjoint k t)
    (t := fun w ↦ z o (L.anchor w)) (s := fun w ↦ z' o (R.anchor w))
    (z := fun i ↦ z o (L.point i)) (y := fun i ↦ z' o (R.point i))
    (fun w hw i hi ↦ congrArg (z o) (L.consistent k t w hw i hi))
    (fun w hw i hi ↦ congrArg (z' o) (R.consistent k u w hw i hi))
  rw [← mul_assoc, mul_div_cancel₀ _ (E.volume_pos o).ne', hleft.mass_eq k o t,
    mul_assoc, ← mul_add]
  refine congrArg (F.q k o * ·) ?_
  exact he

/-- Finite upper estimate, including the exceptional-permutation cost and
the oscillation paid to replace input-dependent mass by its mean. -/
theorem upper {z z' : Ω → α → ℝ} (hN : 0 < N) (hG : 0 ≤ G) (hK : 0 < K)
    (hz : ∀ o x, |z o x| ≤ 1) (hz' : ∀ o x, |z' o x| ≤ 1)
    (hl : L.Bounded z K) (hr : R.Bounded z' K)
    {ε : ℝ} (hosc : ∀ o u, |F.volume u - F.volume o| ≤ ε) :
    E.meanMass * E.law.mean (E.signal z z') ≤
      2 * groupFactor N K * (G * Λ) + 2 * ε + E.meanMass * (2 / (N : ℝ) ^ 89) := by
  have h := E.law.upper F.volume (E.outcome z z')
    (fun t u ↦ charge F L z (R.atoms u) t) (fun t u ↦ charge F R z' (L.atoms t) u)
    hosc (E.outcome_bound hz hz') (E.pair_identity z z')
    (fun u ↦ settings_bound E.law.nonneg (E.leftSettings u) hN hG hK hz hl)
    (fun t ↦ settings_bound E.law.nonneg (E.rightSettings t) hN hG hK hz' hr)
  refine h.trans_eq ?_
  unfold meanMass Channel.priorMean
  ring

/-! ## Conditional assumptions and a one-sided test -/

open Posterior

variable {d : α → α → ℝ} {ω : Y → ℝ} {u η δ s ε : ℝ}

/-- Simultaneous relative control under the posterior of each live record. -/
structure Relative (d : α → α → ℝ) (ω : Y → ℝ) : Prop where
  nonneg : ∀ y ∈ E.law.live, 0 ≤ ω y
  lower : ∀ y ∈ E.law.live, ∀ x z, (1 - ω y) * d x z ≤
    ∑ o ∈ E.law.possible y, E.law.posterior y o * disagreement (F.X o) x z
  upper : ∀ y ∈ E.law.live, ∀ x z,
    (∑ o ∈ E.law.possible y, E.law.posterior y o * disagreement (F.X o) x z) ≤
      (1 + ω y) * d x z

/-- Only the cut connectivity and total disagreement cost of internal
edges are required, so a tree is sufficient. -/
def TreeBound (A : Finset α) (x : α) (d : α → α → ℝ) (η : ℝ) : Prop :=
  x ∈ A ∧ ∃ edges, Spans A edges ∧ ∑ e ∈ edges, d e.1 e.2 ≤ η

section RecordBounds

omit [DecidableEq κ]

theorem split_bound (h : E.Relative d ω) {y : Y} (hy : y ∈ E.law.live)
    {A : Finset α} {x : α} (ht : TreeBound A x d η) :
    ∑ o ∈ E.law.possible y, E.law.posterior y o * splitMark (F.X o) A x ≤ (1 + ω y) * η := by
  obtain ⟨hx, edges, hs, he⟩ := ht
  exact split_probability hs hx _ _ (fun o _ ↦ E.law.posterior_nonneg y o) _ d (h.nonneg y hy)
    (fun e _ ↦ h.upper y hy e.1 e.2) he

theorem tile_bound (h : E.Relative d ω) {y : Y} (hy : y ∈ E.law.live)
    {x z : α} (hc : d x z ≤ δ) :
    ∑ o ∈ E.law.possible y, E.law.posterior y o * disagreement (F.X o) x z ≤ (1 + ω y) * δ :=
  (h.upper y hy x z).trans (mul_le_mul_of_nonneg_left hc (add_nonneg zero_le_one (h.nonneg y hy)))

/-- The two admissible cases for a one-sided test. For a moving singleton
it suffices to control the other atom's tree in units of this pair's own
distance. -/
def OneCase (rep : ι → α) (d : α → α → ℝ) (η : ℝ) (y : Y) : Prop :=
  let i := (E.cellAt y).left
  let j := (E.cellAt y).right
  (TreeBound (F.atom i) (rep i) d η ∧ TreeBound (F.atom j) (rep j) d η) ∨
    (F.atom i = {rep i} ∧ TreeBound (F.atom j) (rep j) d (d (rep i) (rep j) / 5))

theorem sign_lower (h : E.Relative d ω) (rep : ι → α) {y : Y} (hy : y ∈ E.law.live)
    (hs : 0 ≤ s) (hη : 0 ≤ η) (hcase : E.OneCase rep d η y)
    (hsep : s ≤ d (rep (E.cellAt y).left) (rep (E.cellAt y).right))
    (hclose : d (rep (E.cellAt y).left) (L.point (E.cellAt y).left) ≤ δ) :
    s / 2 - 2 * s * ω y - (1 + ω y) * (4 * η + 2 * δ) ≤
      E.signal (fun o x ↦ 2 * bit (F.X o) x - 1) (fun _ _ ↦ 0) y := by
  let c := E.cellAt y
  let D := d (rep c.left) (rep c.right)
  have hω := h.nonneg y hy
  have hp := fun o (_ : o ∈ E.law.possible y) ↦ E.law.posterior_nonneg y o
  have hf := fun o (_ : o ∈ E.law.possible y) ↦ F.submodular o
  have hrel := h.lower y hy (rep c.left) (rep c.right)
  have he := E.positive y hy
  have hraw : s / 2 - 2 * s * ω y - 4 * ((1 + ω y) * η) ≤
      ∑ o ∈ E.law.possible y, E.law.posterior y o *
        (jump F.atom (F.f o) (F.X o) c.pre c.left c.right * (2 * bit (F.X o) (rep c.left) - 1)) := by
    rcases hcase with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · refine le_trans ?_ (mixed_lower F.atom _ _ _ _ hp hf (E.disjoint y) he
        (E.split_bound h hy hi) (E.split_bound h hy hj) hs hsep hrel)
      linarith only [hs, mul_nonneg hs hω]
    · refine le_trans (sub_le_self _ (show 0 ≤ 4 * ((1 + ω y) * η) by positivity)) ?_
      refine unanimous_moving_lower F.atom _ _ _ _ hp hf (E.disjoint y) he ?_ hs hsep hω hrel ?_
      · intro o _
        rw [hi]
        split
        · rename_i hmem
          exact inter_singleton_of_mem hmem
        · rename_i hmem
          exact inter_singleton_of_notMem hmem
      · intro hsmall
        refine (E.split_bound h hy hj).trans ?_
        have hd : 0 ≤ D := hs.trans hsep
        change (1 + ω y) * (D / 5) ≤ D / 4
        linarith only [mul_le_mul_of_nonneg_right hsmall hd]
  have htest := Anchor.one_anchor_lower F.atom _ _ _ _ hp hf (E.disjoint y)
    (E.tile_bound h hy hclose) hraw
  simp only [signal, Channel.conditional, outcome, test, sub_zero]
  exact le_trans (le_of_eq (by ring)) htest

end RecordBounds

/-- A one-sided pressure bound from the actual finite sample law. The fixed
side can be represented by one tile. Its coefficient is zero. -/
theorem one_sided (hN : 0 < N) (hG : 0 ≤ G) (hK : 0 < K)
    (hsize : ∀ i, ((L.size i + 1 : ℕ) : ℝ) ≤ K ^ 2)
    (hosc : ∀ o u, |F.volume u - F.volume o| ≤ ε)
    (h : E.Relative d ω) (hmean : E.law.mean ω ≤ 1 / 16)
    (rep : ι → α) (hs : 0 < s) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hcase : ∀ y ∈ E.law.live, E.OneCase rep d η y)
    (hsep : ∀ y ∈ E.law.live, s ≤ d (rep (E.cellAt y).left) (rep (E.cellAt y).right))
    (hclose : ∀ y ∈ E.law.live, d (rep (E.cellAt y).left) (L.point (E.cellAt y).left) ≤ δ)
    (hsmall : 8 * (2 / (N : ℝ) ^ 89 + 2 * (4 * η + 2 * δ)) ≤ s) :
    E.meanMass * s ≤ 4 * (2 * groupFactor N K * (G * Λ) + 2 * ε) := by
  let z := fun o x ↦ 2 * bit (F.X o) x - 1
  have hz (o : Ω) (x : α) : |z o x| ≤ 1 := by
    by_cases hx : x ∈ F.X o <;> norm_num [z, bit, hx]
  have hl : L.Bounded z K := by
    intro o i
    refine le_trans ?_ (hsize i)
    have ht := sum_le_card_nsmul univ (fun j ↦ z o (L.anchor (L.tilesOf i j)) ^ 2) 1
      (fun j _ ↦ by simpa using sq_le_sq.mpr ((hz o _).trans (le_abs_self _)))
    simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using ht
  have hr : R.Bounded (fun (_ : Ω) _ ↦ 0) K := by
    intro o i
    simp [sq_nonneg]
  have hu := E.upper hN hG hK hz (fun _ _ ↦ by simp) hl hr hosc
  exact Anchor.one_scale E.law.live (fun y _ ↦ E.law.records_nonneg y) E.law.records_total
    hmean hs.le (by positivity) E.meanMass_nonneg hsmall
    (fun y hy ↦ E.sign_lower h rep hy hs.le hη (hcase y hy) (hsep y hy) (hclose y hy)) hu

/-! ## Two-sided coefficients obtained from the finite anchor plan -/

open Centering

private theorem square_average {W : Type*} {T : Finset W} (p : Row T) (g : W → ℝ) :
    (p.avg g) ^ 2 ≤ p.avg (fun w ↦ g w ^ 2) := by
  let m := p.avg g
  have hv : 0 ≤ ∑ w ∈ T, p.coeff w * (g w - m) ^ 2 :=
    sum_nonneg fun w hw ↦ mul_nonneg (p.nonneg w hw) (sq_nonneg _)
  have he : (∑ w ∈ T, p.coeff w * (g w - m) ^ 2) =
      p.avg (fun w ↦ g w ^ 2) - 2 * m * p.avg g + m ^ 2 := by
    have hconst : m ^ 2 = ∑ w ∈ T, p.coeff w * m ^ 2 := (p.avg_const _).symm
    conv => rhs; rw [hconst, Row.avg, Row.avg, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [he] at hv
  unfold m at hv
  linarith only [hv]

omit [DecidableEq α] in
private theorem norm_average {W : Type*} {T : Finset W} (p : Row T)
    {V : Finset α} (g : W → α → ℝ) (h : ∀ w, ∑ i ∈ V, g w i ^ 2 ≤ K ^ 2) :
    ∑ i ∈ V, (p.avg (fun w ↦ g w i)) ^ 2 ≤ K ^ 2 := by
  calc
    _ ≤ ∑ i ∈ V, p.avg (fun w ↦ g w i ^ 2) :=
      sum_le_sum fun i _ ↦ square_average p (fun w ↦ g w i)
    _ = p.avg (fun w ↦ ∑ i ∈ V, g w i ^ 2) := by simp only [Row.avg, mul_sum]; rw [sum_comm]
    _ ≤ p.avg (fun _ ↦ K ^ 2) := p.avg_mono fun w _ ↦ h w
    _ = _ := p.avg_const _

variable {V : Finset α} {rep : ι → α}

/-- Public anchor set, internal tree witnesses and distances within tiles.
These do not refer to the hidden input given the recorded outcome. -/
structure Anchors (V : Finset α) (rep : ι → α) (d : α → α → ℝ) (η δ : ℝ) : Prop where
  geometry : Anchor.Geometry V d
  leftSet : ∀ i j, L.anchor (L.tilesOf i j) ∈ V
  rightSet : ∀ i j, R.anchor (R.tilesOf i j) ∈ V
  leftLive : ∀ y ∈ E.law.live, L.point (E.cellAt y).left ∈ V
  rightLive : ∀ y ∈ E.law.live, R.point (E.cellAt y).right ∈ V
  leftTree : ∀ y ∈ E.law.live, TreeBound (F.atom (E.cellAt y).left) (rep (E.cellAt y).left) d η
  rightTree : ∀ y ∈ E.law.live, TreeBound (F.atom (E.cellAt y).right) (rep (E.cellAt y).right) d η
  leftClose : ∀ y ∈ E.law.live, d (rep (E.cellAt y).left) (L.point (E.cellAt y).left) ≤ δ
  rightClose : ∀ y ∈ E.law.live, d (rep (E.cellAt y).right) (R.point (E.cellAt y).right) ≤ δ

def distance (d : α → α → ℝ) (y : Y) : ℝ :=
  d (L.point (E.cellAt y).left) (R.point (E.cellAt y).right)

omit [DecidableEq κ] in
/-- Construct the analytical coefficients at one scale. A single vector
for each input is obtained by averaging the independent partitions before
applying the permutation bound. This choice is fixed across all tapes and
all records. -/
theorem coefficients [Fintype α] (h : E.Relative d ω) (ha : E.Anchors V rep d η δ)
    {t a : ℝ} (ht : 0 < t) (hsize : 4 * t * ((Nat.clog 2 V.card : ℝ) + 1) ≤ a)
    (hm : ∀ o k, HasMatching
      (fun x y ↦ d x y ≤ 4 * a ∧ bit (F.X o) x ≠ bit (F.X o) y) V k → (k : ℝ) ≤ K ^ 2 / 4) :
    ∃ z : Ω → α → ℝ, (∀ o x, |z o x| ≤ 1) ∧ L.Bounded z K ∧ R.Bounded z K ∧
      ∀ y ∈ E.law.live,
        (if t ≤ E.distance d y ∧ E.distance d y < 2 * t then max 0 ((1 - ω y) * t / 2) else 0) -
          (1 + ω y) * (8 * η + 4 * δ) ≤ E.signal z z y := by
  obtain ⟨p, b, hb, hnorm, hsep⟩ := Anchor.plan ha.geometry ht hsize
  let z (o : Ω) (x : α) := p.avg (fun a ↦ Anchor.value (b a) (F.X o) x)
  have hbound (o : Ω) : ∑ x ∈ V, z o x ^ 2 ≤ K ^ 2 := by
    refine norm_average p (fun a x ↦ Anchor.value (b a) (F.X o) x) ?_
    intro a
    exact (hnorm a _ _ (hm o)).trans_eq (by ring)
  refine ⟨z, ?_, L.of_norm ha.leftSet hbound, R.of_norm ha.rightSet hbound, ?_⟩
  · intro o x
    exact average_abs univ p.nonneg p.total (fun a _ ↦ hb a (F.X o) x)
  intro y hy
  let c := E.cellAt y
  have hlower := Anchor.two_anchor_lower p b F.atom (E.law.possible y) (E.law.posterior y) F.f F.X
    (fun o _ ↦ E.law.posterior_nonneg y o) (fun o _ ↦ F.submodular o) (E.disjoint y)
    (E.positive y hy) (E.split_bound h hy (ha.leftTree y hy))
    (E.split_bound h hy (ha.rightTree y hy)) (E.tile_bound h hy (ha.leftClose y hy))
    (E.tile_bound h hy (ha.rightClose y hy)) (d := d)
    (h.lower y hy (L.point c.left) (R.point c.right)) ht.le
    (hsep _ (ha.leftLive y hy) _ (ha.rightLive y hy))
  refine le_trans hlower (le_of_eq ?_)
  unfold signal Channel.conditional
  refine sum_congr rfl ?_
  intro o _
  rw [Row.avg_mul, Row.avg_sub]
  rfl

private theorem scale_norm (K : ℝ) (j : ℕ) :
    K ^ 2 * 2 ^ j / 4 ≤ (K * (3 / 2) ^ j) ^ 2 / 4 := by
  rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (sq_nonneg _))
    (by norm_num)

private theorem scale_charge (N : ℕ) (K G Λ : ℝ) (hε : 0 ≤ ε) (j : ℕ) :
    2 * groupFactor N (K * (3 / 2) ^ j) * (G * Λ) + 2 * ε ≤
      (2 * groupFactor N K * (G * Λ) + 2 * ε) * (3 / 2) ^ j := by
  have h := mul_le_mul_of_nonneg_left (one_le_pow₀ (show (1 : ℝ) ≤ 3 / 2 by norm_num) (n := j))
    (show 0 ≤ 2 * ε by positivity)
  unfold groupFactor threshold
  linarith only [h]

/-- Finite two-sided pressure bound. The same program, observation law and
posterior error are used at every scale. The hard matching hypothesis has
the expected linear growth in the scale. The coefficient `K` is its
first-scale square-root bound with the factor from the endpoint cover
included. No separate concentration or per-scale upper or lower estimates
are hypotheses of this theorem. -/
theorem two_sided [Fintype α] (hN : 0 < N) (hG : 0 ≤ G) (hΛ : 0 ≤ Λ) (hK : 0 < K)
    (hε : 0 ≤ ε) (hosc : ∀ o u, |F.volume u - F.volume o| ≤ ε)
    (h : E.Relative d ω) (hmean : E.law.mean ω ≤ 1 / 4) (ha : E.Anchors V rep d η δ)
    (hs : 0 < s) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    {n : ℕ} (hcover : ∀ y ∈ E.law.live, s ≤ E.distance d y ∧ E.distance d y < s * 2 ^ n)
    {r : ℝ} (hr : 4 * ((Nat.clog 2 V.card : ℝ) + 1) ≤ r)
    (hm : ∀ j ∈ range n, ∀ o k, HasMatching
      (fun x y ↦ d x y ≤ 4 * (s * 2 ^ j * r) ∧ bit (F.X o) x ≠ bit (F.X o) y) V k →
        (k : ℝ) ≤ K ^ 2 * 2 ^ j / 4)
    (hsmall : 32 * (2 / (N : ℝ) ^ 89 + 2 * (8 * η + 4 * δ)) ≤ s) :
    E.meanMass * s ≤ 32 * (2 * groupFactor N K * (G * Λ) + 2 * ε) := by
  have at_scale (j : ℕ) : ∃ Z : Y → ℝ, j ∈ range n →
      (∀ y ∈ E.law.live,
        (if s * 2 ^ j ≤ E.distance d y ∧ E.distance d y < 2 * (s * 2 ^ j)
          then max 0 ((1 - ω y) * (s * 2 ^ j) / 2) else 0) -
            (1 + ω y) * (8 * η + 4 * δ) ≤ Z y) ∧
      E.meanMass * E.law.mean Z ≤ (2 * groupFactor N K * (G * Λ) + 2 * ε) * (3 / 2) ^ j +
        E.meanMass * (2 / (N : ℝ) ^ 89) := by
    by_cases hj : j ∈ range n
    · have ht : 0 < s * 2 ^ j := by positivity
      have hsize : 4 * (s * 2 ^ j) * ((Nat.clog 2 V.card : ℝ) + 1) ≤ s * 2 ^ j * r :=
        le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hr ht.le)
      obtain ⟨z, hz, hl, hr', hlo⟩ := E.coefficients h ha ht hsize
        (fun o k hk ↦ (hm j hj o k hk).trans (scale_norm K j))
      have hu := E.upper hN hG (by positivity : 0 < K * (3 / 2) ^ j) hz hz hl hr' hosc
      exact ⟨E.signal z z, fun _ ↦ ⟨hlo, hu.trans (add_le_add (scale_charge N K G Λ hε j) le_rfl)⟩⟩
    · exact ⟨fun _ ↦ 0, fun he ↦ False.elim (hj he)⟩
  choose Z hz using at_scale
  have hB : 0 ≤ 2 * groupFactor N K * (G * Λ) + 2 * ε :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (groupFactor_nonneg _ hK.le))
      (mul_nonneg hG hΛ)) (by positivity)
  exact Anchor.two_scales E.law.live (fun y _ ↦ E.law.records_nonneg y) E.law.records_total
    h.nonneg hmean hs (by positivity) hcover E.meanMass_nonneg hB (by positivity) hsmall
    (Z := Z) (fun j hj ↦ (hz j hj).1) (fun j hj ↦ (hz j hj).2)

end Probe

end SFM.PressureAssembly

end

