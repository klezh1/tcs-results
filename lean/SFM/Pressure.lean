module

public import SFM.Clock
public import SFM.SampleGrid
public import SFM.Posterior

/-!
# Lifted slack and the measured cell experiment

For each activation pattern the rectangle slacks use the actual prefixes of
that pattern. Their sum is dominated by the slack of the given lift. Averaging
uses only the activation marginals.

For fixed input and orders, the two clock orientations use a single draw of
a pair of atoms. The analysis can test the outcome against a function of the
hidden set and the oracle table. Neither is supplied to the sampling program.

The finite posterior estimates account for split atoms by internal edges and
for centering through stochastic rows. The last theorem sums the lower and
upper estimates over half-open dyadic scales. It assumes the upper estimates,
a common transcript law, and explicit small-error bounds. The construction of
the rows with the required norm and Lipschitz bounds, the continuous clock
calculus and the production of the posterior hypotheses are separate steps.
-/

@[expose] public section

noncomputable section

namespace SFM.Pressure

open Finset Interleave Clock SampleGrid

variable {α ι κ Ω : Type*} [DecidableEq α] (A : ι → Finset α) {f : Finset α → ℝ}

/-! ## Domination by the slack of the actual lift -/

/-- The subset inequalities of a lift on consecutive atom minors, each at its
own full prefix. Equality on the whole atom is not needed for domination. -/
def DominatedLift (f : Finset α → ℝ) (b : α → ℝ) (P : Finset α) : List ι → Prop
  | [] => True
  | i :: u => (∀ T ⊆ A i, ∑ x ∈ T, b x ≤ f (P ∪ T) - f P) ∧
      DominatedLift f b (P ∪ A i) u

theorem lift_le_selected (X : Finset α) {P : Finset α} {b : α → ℝ} {u : List ι}
    (hu : u.Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hb : DominatedLift A f b P u) :
    ∑ x ∈ X ∩ cover A u, b x ≤ scan A (selectedPrice A f X) P u := by
  induction u generalizing P with
  | nil => simp [cover, scan]
  | cons i u ih =>
    obtain ⟨hi, hu⟩ := List.pairwise_cons.mp hu
    have hd : Disjoint (A i) (cover A u) := by
      have he : Disjoint (cover A [i]) (cover A u) :=
        disjoint_cover A fun j hj ↦ by rw [List.mem_singleton.mp hj]; exact hi
      simpa [cover] using he
    rw [DominatedLift] at hb
    rw [cover, inter_union_distrib_left, sum_union (hd.mono inter_subset_right inter_subset_right),
      scan]
    exact add_le_add (hb.1 _ inter_subset_right) (ih hu hb.2)

/-- The active rectangles may be treated as single blocks. The argument is
valid for any selected set `X`, without using its optimality. -/
theorem windowSlacks_le_lift (hf : IsSubmodular f) (h0 : f ∅ = 0)
    {X : Finset α} {b : α → ℝ} {ws : List (List ι)}
    (hX : X ⊆ cover A ws.flatten)
    (hw : ws.flatten.Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hb : DominatedLift A f b ∅ ws.flatten) :
    windowSlacks A f X ∅ ws ≤ f X - ∑ x ∈ X, b x := by
  have hl := lift_le_selected A X hw hb
  rw [inter_eq_left.mpr hX] at hl
  refine le_trans (windowSlacks_le A hf X ∅ hw) ?_
  rw [localSlack, inter_eq_left.mpr hX, empty_union, h0, sub_zero]
  exact sub_le_sub_left hl _

theorem localSlack_subinterval_le (hf : IsSubmodular f) (X P : Finset α)
    {a u b : List ι} (hp : (a ++ u ++ b).Pairwise (fun i j ↦ Disjoint (A i) (A j))) :
    localSlack A f X (P ∪ cover A a) u ≤ localSlack A f X P (a ++ u ++ b) := by
  obtain ⟨hau, hb, hd⟩ := List.pairwise_append.mp hp
  obtain ⟨ha, _, he⟩ := List.pairwise_append.mp hau
  calc
    _ ≤ localSlack A f X P a + localSlack A f X (P ∪ cover A a) u :=
      le_add_of_nonneg_left (localSlack_nonneg A hf _ _ ha)
    _ ≤ localSlack A f X P (a ++ u) := localSlack_superadditive A hf X P (disjoint_cover A he)
    _ ≤ localSlack A f X P (a ++ u) + localSlack A f X (P ∪ cover A (a ++ u)) b :=
      le_add_of_nonneg_right (localSlack_nonneg A hf _ _ hb)
    _ ≤ _ := localSlack_superadditive A hf X P (disjoint_cover A hd)

section Activations

variable [DecidableEq κ]

/-- A fixed list of windows `l` in their actual order. Each active window
contains its prescribed rectangle between two arbitrary lists. The specified
number `D i` must be that rectangle's bracket at its true prefix. -/
def ActiveRectangles (f : Finset α → ℝ) (X P : Finset α) (l : List κ)
    (order : κ → List ι) (active : κ → Bool) (D : κ → ℝ) : Prop :=
  ∀ i ∈ l, active i = true → ∃ a u b : List ι,
    order i = a ++ u ++ b ∧
    D i = localSlack A f X (P ∪ before (fun j ↦ cover A (order j)) l i ∪ cover A a) u

theorem active_le_windows (hf : IsSubmodular f) {X P : Finset α} {l : List κ}
    {order : κ → List ι} {active : κ → Bool} {D : κ → ℝ}
    (hl : l.Nodup)
    (hw : (l.map order).flatten.Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hr : ActiveRectangles A f X P l order active D) :
    ∑ i ∈ l.toFinset, (if active i then D i else 0) ≤ windowSlacks A f X P (l.map order) := by
  unfold windowSlacks
  induction l generalizing P with
  | nil => simp [scan]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.flatten_cons, List.pairwise_append] at hw
    rw [List.toFinset_cons, sum_insert (by simpa using hi), List.map_cons, scan]
    refine add_le_add ?_ (ih hl hw.2.1 ?_)
    · split
      · rename_i ha
        obtain ⟨a, u, b, he, he'⟩ := hr i List.mem_cons_self ha
        have hp := hw.1
        rw [he] at hp
        rw [he', before, ite_eq_left rfl, union_empty, he]
        exact localSlack_subinterval_le A hf X P hp
      · exact localSlack_nonneg A hf X P hw.1
    · intro j hj hact
      have hij : i ≠ j := by rintro rfl; exact hi hj
      obtain ⟨a, u, b, he, he'⟩ := hr j (List.mem_cons_of_mem _ hj) hact
      refine ⟨a, u, b, he, ?_⟩
      simpa only [before, ite_eq_right hij, union_assoc] using he'

/-- The finite activation average depends only on the marginals `p`. Different
patterns may change the entire lifted vector. -/
theorem activation_budget (hf : IsSubmodular f) (h0 : f ∅ = 0) (X : Finset α)
    {l : List κ} (hl : l.Nodup) (T : Finset Ω) (q : Ω → ℝ) (hq : ∀ o ∈ T, 0 ≤ q o)
    (active : Ω → κ → Bool) (p D : κ → ℝ) (order : Ω → κ → List ι) (b : Ω → α → ℝ)
    (hp : ∀ i ∈ l, ∑ o ∈ T, (if active o i then q o else 0) = p i)
    (hr : ∀ o ∈ T, ActiveRectangles A f X ∅ l (order o) (active o) D)
    (hX : ∀ o ∈ T, X ⊆ cover A (l.map (order o)).flatten)
    (hw : ∀ o ∈ T, (l.map (order o)).flatten.Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hb : ∀ o ∈ T, DominatedLift A f (b o) ∅ (l.map (order o)).flatten) :
    ∑ i ∈ l.toFinset, p i * D i ≤ ∑ o ∈ T, q o * (f X - ∑ x ∈ X, b o x) := by
  have he : ∑ i ∈ l.toFinset, p i * D i =
      ∑ o ∈ T, q o * ∑ i ∈ l.toFinset, (if active o i then D i else 0) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro i hi
    rw [← hp i (List.mem_toFinset.mp hi), sum_mul]
    exact sum_congr rfl fun o _ ↦ by split <;> simp
  rw [he]
  refine sum_le_sum ?_
  intro o ho
  exact mul_le_mul_of_nonneg_left
    ((active_le_windows A hf hl (hw o ho) (hr o ho)).trans
      (windowSlacks_le_lift A hf h0 (hX o ho) (hw o ho) (hb o ho))) (hq o ho)

end Activations

/-! ## Testing one cell in both orientations -/

theorem scan_add (F G : Finset α → ι → ℝ) (P : Finset α) (u : List ι) :
    scan A (fun Q i ↦ F Q i + G Q i) P u = scan A F P u + scan A G P u := by
  induction u generalizing P with
  | nil => simp [scan]
  | cons i u ih => rw [scan, ih, scan, scan]; ring

theorem grid_add (H K : Finset α → ι → ι → ℝ) (P : Finset α) (u v : List ι) :
    grid A (fun Q i j ↦ H Q i j + K Q i j) P u v =
      grid A H P u v + grid A K P u v := by
  unfold grid
  simp only [scan_add]

theorem scan_mul (F : Finset α → ι → ℝ) (P : Finset α) (u : List ι) (c : ℝ) :
    scan A (fun Q i ↦ F Q i * c) P u = scan A F P u * c := by
  induction u generalizing P with
  | nil => simp [scan]
  | cons i u ih => rw [scan, ih, scan, add_mul]

theorem grid_mul (H : Finset α → ι → ι → ℝ) (P : Finset α) (u v : List ι) (c : ℝ) :
    grid A (fun Q i j ↦ H Q i j * c) P u v = grid A H P u v * c := by
  unfold grid
  simp only [scan_mul]

/-- The tile coefficient may be read from any atom in that tile. -/
theorem weighted_grid (f : Finset α → ℝ) (X P : Finset α) (v : List ι)
    {ws : List (List ι)} {t : List ι → ℝ} {z : ι → ℝ}
    (hz : ∀ w ∈ ws, ∀ i ∈ w, z i = t w) :
    weighted A f X P v t ws =
      grid A (fun Q i j ↦ jumpNum A f X Q i j * z i) P ws.flatten v := by
  unfold weighted
  induction ws generalizing P with
  | nil => simp [scan]
  | cons w ws ih =>
    rw [scan, List.flatten_cons, grid_append_left, ih _ (fun q hq ↦ hz q (List.mem_cons_of_mem _ hq))]
    congr 1
    rw [mul_comm, tileJump, ← grid_mul]
    exact grid_congr A _ fun _ i hi _ _ ↦ by rw [hz w List.mem_cons_self i hi]

section Scored

variable [DecidableEq ι]

/-- Analytical test of the sampled pair. Its prefix is determined by the two
public lists. Neither the hidden set nor this test is used by `sample`. -/
def score (f : Finset α → ℝ) (X P : Finset α) (u v : List ι) (K : ι → ι → ℝ) :
    Option (ι × ι) → ℝ
  | none => 0
  | some (i, j) => jump A f X (P ∪ before A u i ∪ before A v j) i j * K i j

/-- The one sampled pair recovers the sum of the signed contributions, with
zero total giving a zero identity. -/
theorem sampled_grid (hf : IsSubmodular f) (X P : Finset α) {u v : List ι}
    (hu : u.Nodup) (hv : v.Nodup) (hd : Disjoint (cover A u) (cover A v)) (K : ι → ι → ℝ) :
    mass f P (cover A u) (cover A v) *
        Program.mean f (score A f X P u v K) (sample A P u v) =
      grid A (fun Q i j ↦ jumpNum A f X Q i j * K i j) P u v := by
  rw [sample_scaled A _ hf P hd]
  unfold grid
  refine scan_congr_before A hu _ ?_
  intro i hi
  refine scan_congr_before A hv _ ?_
  intro j hj
  have hij := hd.mono (atom_subset_cover A hi) (atom_subset_cover A hj)
  rw [testedCell, score, ← mul_assoc, cell_mul_jump A hf X _ hij]

theorem one_sided_cell (hf : IsSubmodular f) (X P : Finset α)
    {ws : List (List ι)} {v : List ι} (hu : ws.flatten.Nodup) (hv : v.Nodup)
    (hd : Disjoint (cover A ws.flatten) (cover A v)) {t : List ι → ℝ} {z : ι → ℝ}
    (hz : ∀ w ∈ ws, ∀ i ∈ w, z i = t w) :
    mass f P (cover A ws.flatten) (cover A v) *
        Program.mean f (score A f X P ws.flatten v (fun i _ ↦ z i))
          (sample A P ws.flatten v) =
      weighted A f X P v t ws := by
  rw [sampled_grid A hf X P hu hv hd, weighted_grid A f X P v hz]

/-- The second orientation uses the transpose of the very same grid and
negates the jump. This is why the sampled statistic takes a difference. -/
theorem two_sided_cell (hf : IsSubmodular f) (X P : Finset α)
    {us vs : List (List ι)} (hu : us.flatten.Nodup) (hv : vs.flatten.Nodup)
    (hd : Disjoint (cover A us.flatten) (cover A vs.flatten))
    {t s : List ι → ℝ} {z y : ι → ℝ}
    (hz : ∀ w ∈ us, ∀ i ∈ w, z i = t w) (hy : ∀ w ∈ vs, ∀ j ∈ w, y j = s w) :
    mass f P (cover A us.flatten) (cover A vs.flatten) *
        Program.mean f (score A f X P us.flatten vs.flatten (fun i j ↦ z i - y j))
          (sample A P us.flatten vs.flatten) =
      weighted A f X P vs.flatten t us + weighted A f X P us.flatten s vs := by
  rw [sampled_grid A hf X P hu hv hd, weighted_grid A f X P _ hz, weighted_grid A f X P _ hy,
    grid_transpose A _ P vs.flatten us.flatten, ← grid_add]
  refine grid_congr A _ ?_
  intro Q i _ j _
  unfold jumpNum
  rw [mass_comm f Q (X ∩ A j) (A i), mass_comm f Q (A j) (X ∩ A i)]
  ring

/-! ## Normalization and selection of a window -/

omit [DecidableEq ι] in
/-- Multiplying the probability of choosing this window by a conditional
expectation converts the grid into its scaled contribution. This identity
remains valid at an individual window of zero width. -/
theorem window_sample (hf : IsSubmodular f) (P : Finset α) {u v : List ι}
    (hd : Disjoint (cover A u) (cover A v)) (p θ m : ℝ) (g : Option (ι × ι) → ℝ) :
    (p * mass f P (cover A u) (cover A v) / θ) / m *
        Program.mean f g (sample A P u v) =
      (p * grid A (testedCell A g f) P u v / θ) / m := by
  rw [← sample_scaled A g hf P hd]
  ring

/-- Joint probability of selecting this window and its specified cell, with
the factors `p`, `θ` and total normalized mass `m` written explicitly. -/
theorem window_cell (hf : IsSubmodular f) (P : Finset α) {a b c d : List ι} (i j : ι)
    (hu : (a ++ i :: b).Nodup) (hv : (c ++ j :: d).Nodup)
    (hd : Disjoint (cover A (a ++ i :: b)) (cover A (c ++ j :: d))) (p θ m : ℝ) :
    (p * mass f P (cover A (a ++ i :: b)) (cover A (c ++ j :: d)) / θ) / m *
        Program.mean f (fun x ↦ if x = some (i, j) then 1 else 0)
          (sample A P (a ++ i :: b) (c ++ j :: d)) =
      (p * cell A f (P ∪ cover A a ∪ cover A c) i j / θ) / m := by
  rw [window_sample A hf P hd]
  have hu' : (a ++ [i] ++ b).Nodup := by simpa using hu
  have hv' : (c ++ [j] ++ d).Nodup := by simpa using hv
  have he := subrectangle_mass A f P hu' hv'
  simp only [List.append_assoc, List.singleton_append, cover, union_empty] at he
  rw [cell, ← he]
  congr 4
  funext Q k l
  by_cases hi : k = i <;> by_cases hj : l = j <;> simp [testedCell, hi, hj]

omit [DecidableEq α] [DecidableEq ι] in
/-- Nonnegative window masses normalize to a distribution, including possible
zero windows. -/
theorem window_distribution (I : Finset κ) (w : κ → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    {m : ℝ} (he : m = ∑ i ∈ I, w i) (hm : 0 < m) :
    (∀ i ∈ I, 0 ≤ w i / m) ∧ ∑ i ∈ I, w i / m = 1 := by
  refine ⟨fun i hi ↦ div_nonneg (hw i hi) hm.le, ?_⟩
  simp only [div_eq_mul_inv, ← sum_mul, ← he, mul_inv_cancel₀ hm.ne']

/-- Conditional on the input and on both orders, the sum of the two weighted
clock expressions is the normalized total times the expected statistic of
one window draw and one cell draw. No lower bound on any particular window
mass is required. -/
theorem two_sided_windows (hf : IsSubmodular f) (X : Finset α) (I : Finset κ)
    (P : κ → Finset α) (us vs : κ → List (List ι)) (t s : κ → List ι → ℝ) (z y : κ → ι → ℝ)
    (p : κ → ℝ) (θ : ℝ) (w : κ → ℝ) (m : ℝ)
    (hu : ∀ k ∈ I, (us k).flatten.Nodup) (hv : ∀ k ∈ I, (vs k).flatten.Nodup)
    (hd : ∀ k ∈ I, Disjoint (cover A (us k).flatten) (cover A (vs k).flatten))
    (hz : ∀ k ∈ I, ∀ a ∈ us k, ∀ i ∈ a, z k i = t k a)
    (hy : ∀ k ∈ I, ∀ a ∈ vs k, ∀ j ∈ a, y k j = s k a)
    (hw : ∀ k ∈ I, w k =
      p k * mass f (P k) (cover A (us k).flatten) (cover A (vs k).flatten) / θ)
    (hp : ∀ k ∈ I, 0 ≤ p k) (hθ : 0 < θ) (htotal : m = ∑ k ∈ I, w k) (hm : 0 < m) :
    (∀ k ∈ I, 0 ≤ w k / m) ∧ (∑ k ∈ I, w k / m) = 1 ∧
    m * (∑ k ∈ I, (w k / m) * Program.mean f
        (score A f X (P k) (us k).flatten (vs k).flatten (fun i j ↦ z k i - y k j))
        (sample A (P k) (us k).flatten (vs k).flatten)) =
      ∑ k ∈ I, (p k / θ) * (weighted A f X (P k) (vs k).flatten (t k) (us k) +
        weighted A f X (P k) (us k).flatten (s k) (vs k)) := by
  have hw0 (k : κ) (hk : k ∈ I) : 0 ≤ w k := by
    rw [hw k hk]
    exact div_nonneg (mul_nonneg (hp k hk) (mass_nonneg hf _ (hd k hk))) hθ.le
  obtain ⟨hn, he⟩ := window_distribution I w hw0 htotal hm
  refine ⟨hn, he, ?_⟩
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro k hk
  rw [← mul_assoc, mul_div_cancel₀ _ hm.ne', hw k hk,
    ← two_sided_cell A hf X (P k) (hu k hk) (hv k hk) (hd k hk) (hz k hk) (hy k hk)]
  ring

end Scored

/-! ## A mixed cell after conditioning on its transcript -/

open Posterior

/-- An indicator of unequal membership bits. -/
def disagreement (X : Finset α) (x y : α) : ℝ := |bit X x - bit X y|

theorem disagreement_le_one (X : Finset α) (x y : α) : disagreement X x y ≤ 1 := by
  rw [disagreement, abs_sub_le_iff]
  exact ⟨(sub_le_self _ (bit_nonneg X y)).trans (bit_le_one X x),
    (sub_le_self _ (bit_nonneg X x)).trans (bit_le_one X y)⟩

theorem disagreement_eq (X : Finset α) (x y : α) :
    disagreement X x y = (bit X x - bit X y) * (2 * bit X x - 1) := by
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> norm_num [disagreement, bit, hx, hy]

/-- A split occurs when the representative fails to describe every bit of
the atom. -/
def splitMark (X U : Finset α) (x : α) : ℝ :=
  if X ∩ U = (if x ∈ X then U else ∅) then 0 else 1

/-- Cut connectivity of the internal edges is the only tree property needed. -/
def Spans (U : Finset α) (E : Finset (α × α)) : Prop :=
  ∀ T ⊆ U, T.Nonempty → T ≠ U →
    ∃ e ∈ E, (e.1 ∈ T ∧ e.2 ∈ U \ T) ∨ (e.2 ∈ T ∧ e.1 ∈ U \ T)

theorem splitMark_le_edges {U : Finset α} {E : Finset (α × α)} (h : Spans U E)
    {x : α} (hx : x ∈ U) (X : Finset α) :
    splitMark X U x ≤ ∑ e ∈ E, disagreement X e.1 e.2 := by
  unfold splitMark
  by_cases hs : X ∩ U = (if x ∈ X then U else ∅)
  · rw [ite_eq_left hs]
    exact sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [ite_eq_right hs]
  have hn : (X ∩ U).Nonempty := by
    by_cases hm : x ∈ X
    · exact ⟨x, mem_inter.mpr ⟨hm, hx⟩⟩
    rw [ite_eq_right hm] at hs
    exact ne_empty_iff_nonempty.mp hs
  have hne : X ∩ U ≠ U := by
    intro he
    have hm : x ∈ X := (mem_inter.mp (he.symm ▸ hx : x ∈ X ∩ U)).1
    exact hs (by rw [ite_eq_left hm, he])
  have ht {y : α} (hy : y ∈ U \ (X ∩ U)) : y ∉ X :=
    fun hm ↦ (mem_sdiff.mp hy).2 (mem_inter.mpr ⟨hm, (mem_sdiff.mp hy).1⟩)
  obtain ⟨e, he, he'⟩ := h _ inter_subset_right hn hne
  have hdiff : disagreement X e.1 e.2 = 1 := by
    rcases he' with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · simp [disagreement, bit, (mem_inter.mp ha).1, ht hb]
    · simp [disagreement, bit, (mem_inter.mp hb).1, ht ha]
  rw [← hdiff]
  exact single_le_sum (f := fun q ↦ disagreement X q.1 q.2) (fun _ _ ↦ abs_nonneg _) he

/-- A union bound on the measured internal edges, under the conditional
upper bound for each disagreement. -/
theorem split_probability {U : Finset α} {E : Finset (α × α)} (h : Spans U E)
    {x : α} (hx : x ∈ U) (S : Finset Ω) (p : Ω → ℝ) (hp : ∀ o ∈ S, 0 ≤ p o)
    (X : Ω → Finset α) (d : α → α → ℝ) {ω ε : ℝ} (hω : 0 ≤ ω)
    (hedge : ∀ e ∈ E, ∑ o ∈ S, p o * disagreement (X o) e.1 e.2 ≤ (1 + ω) * d e.1 e.2)
    (hcost : ∑ e ∈ E, d e.1 e.2 ≤ ε) :
    ∑ o ∈ S, p o * splitMark (X o) U x ≤ (1 + ω) * ε := by
  calc
    _ ≤ ∑ o ∈ S, p o * (∑ e ∈ E, disagreement (X o) e.1 e.2) :=
      sum_le_sum fun o ho ↦ mul_le_mul_of_nonneg_left (splitMark_le_edges h hx _) (hp o ho)
    _ = ∑ e ∈ E, ∑ o ∈ S, p o * disagreement (X o) e.1 e.2 := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ e ∈ E, (1 + ω) * d e.1 e.2 := sum_le_sum hedge
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hcost (add_nonneg zero_le_one hω)

theorem jump_bits (X : Finset α) {Q : Finset α} {i j : ι} {x y : α}
    (hx : X ∩ A i = if x ∈ X then A i else ∅)
    (hy : X ∩ A j = if y ∈ X then A j else ∅)
    (hc : 0 < cell A f Q i j) :
    jump A f X Q i j = bit X x - bit X y := by
  simpa only [bit, decide_eq_true_eq] using jump_unanimous A X
    (decide (x ∈ X)) (decide (y ∈ X)) (by simpa using hx) (by simpa using hy) hc

/-- An individual sampled cell agrees with both representative bits unless
one of the two atoms is split. -/
theorem jump_error (hf : IsSubmodular f) (X : Finset α) {Q : Finset α}
    {i j : ι} (hd : Disjoint (A i) (A j)) (x y : α) (hc : 0 < cell A f Q i j) :
    |jump A f X Q i j - (bit X x - bit X y)| ≤
      2 * (splitMark X (A i) x + splitMark X (A j) y) := by
  have h : |jump A f X Q i j - (bit X x - bit X y)| ≤ 1 + 1 :=
    (abs_sub _ _).trans (add_le_add (abs_jump_le_one A hf X Q hd) (disagreement_le_one X x y))
  by_cases hx : X ∩ A i = (if x ∈ X then A i else ∅) <;>
    by_cases hy : X ∩ A j = (if y ∈ X then A j else ∅)
  · rw [jump_bits A X hx hy hc]
    simp [splitMark, hx, hy]
  all_goals simp only [splitMark, hx, hy, ↓reduceIte]; linarith only [h]

/-- On a unanimous moving atom the signed contribution cannot be negative,
even if the opposite atom is split. -/
theorem moving_sign (hf : IsSubmodular f) (X : Finset α) {Q : Finset α}
    {i j : ι} (hd : Disjoint (A i) (A j)) {x : α}
    (hx : X ∩ A i = if x ∈ X then A i else ∅) (hc : 0 < cell A f Q i j) :
    0 ≤ jump A f X Q i j * (2 * bit X x - 1) := by
  by_cases hm : x ∈ X
  · rw [ite_eq_left hm] at hx
    rw [jump, jumpNum, hx, bit, ite_eq_left hm]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr (mass_mono_right hf Q hd inter_subset_right))
      hc.le) (by norm_num)
  · rw [ite_eq_right hm] at hx
    rw [jump, jumpNum, hx, mass_empty_left, bit, ite_eq_right hm]
    exact mul_nonneg_of_nonpos_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (mass_nonneg hf Q (hd.mono_right inter_subset_right))) hc.le) (by norm_num)

theorem moving_split_error (hf : IsSubmodular f) (X : Finset α) {Q : Finset α}
    {i j : ι} (hd : Disjoint (A i) (A j)) {x : α} (y : α)
    (hx : X ∩ A i = if x ∈ X then A i else ∅) (hc : 0 < cell A f Q i j) :
    disagreement X x y ≤ jump A f X Q i j * (2 * bit X x - 1) + splitMark X (A j) y := by
  by_cases hy : X ∩ A j = (if y ∈ X then A j else ∅)
  · rw [splitMark, ite_eq_left hy, add_zero, jump_bits A X hx hy hc, disagreement_eq]
  · rw [splitMark, ite_eq_right hy]
    exact (disagreement_le_one X x y).trans (le_add_of_nonneg_left (moving_sign A hf X hd hx hc))

section Conditional

variable (S : Finset Ω) (p : Ω → ℝ) (F : Ω → Finset α → ℝ) (X : Ω → Finset α)
  {Q : Finset α} {i j : ι} {x y : α}

/-- Mixed-cell estimate with separate conditional bounds on the two split
probabilities. Summing the edge estimates of `split_probability` gives the
hypotheses without any independence between the hidden set and the cell. -/
theorem mixed_error (hp : ∀ o ∈ S, 0 ≤ p o) (hf : ∀ o ∈ S, IsSubmodular (F o))
    (hd : Disjoint (A i) (A j)) (hc : ∀ o ∈ S, 0 < cell A (F o) Q i j)
    {r : ℝ} (hx : ∑ o ∈ S, p o * splitMark (X o) (A i) x ≤ r)
    (hy : ∑ o ∈ S, p o * splitMark (X o) (A j) y ≤ r) :
    ∑ o ∈ S, p o * |jump A (F o) (X o) Q i j - (bit (X o) x - bit (X o) y)| ≤ 4 * r := by
  calc
    _ ≤ ∑ o ∈ S, p o * (2 * (splitMark (X o) (A i) x + splitMark (X o) (A j) y)) :=
      sum_le_sum fun o ho ↦ mul_le_mul_of_nonneg_left (jump_error A (hf o ho) _ hd x y (hc o ho))
        (hp o ho)
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib]
      simp_rw [mul_left_comm _ (2 : ℝ)]
      rw [← mul_sum, ← mul_sum]
      linarith only [hx, hy]

/-- In particular the two internal trees cost at most four times their common
conditional disagreement budget. The weights are for the posterior at the
realized transcript. -/
theorem mixed_tree_error (hp : ∀ o ∈ S, 0 ≤ p o) (hf : ∀ o ∈ S, IsSubmodular (F o))
    (hd : Disjoint (A i) (A j)) (hc : ∀ o ∈ S, 0 < cell A (F o) Q i j)
    (hx : x ∈ A i) (hy : y ∈ A j)
    {E G : Finset (α × α)} (hi : Spans (A i) E) (hj : Spans (A j) G)
    (d : α → α → ℝ) {ω ε : ℝ} (hω : 0 ≤ ω)
    (hedge : ∀ e ∈ E ∪ G, ∑ o ∈ S, p o * disagreement (X o) e.1 e.2 ≤ (1 + ω) * d e.1 e.2)
    (hE : ∑ e ∈ E, d e.1 e.2 ≤ ε) (hG : ∑ e ∈ G, d e.1 e.2 ≤ ε) :
    ∑ o ∈ S, p o * |jump A (F o) (X o) Q i j - (bit (X o) x - bit (X o) y)| ≤
      4 * ((1 + ω) * ε) := by
  exact mixed_error A S p F X hp hf hd hc
    (split_probability hi hx S p hp X d hω (fun e he ↦ hedge e (mem_union_left _ he)) hE)
    (split_probability hj hy S p hp X d hω (fun e he ↦ hedge e (mem_union_right _ he)) hG)

/-- The one-sided lower bound in case (a), with `r` the common split
probability bound. The loss uses the separation scale `s`, including when
the actual pair distance `d` is much larger. -/
theorem mixed_lower (hp : ∀ o ∈ S, 0 ≤ p o) (hf : ∀ o ∈ S, IsSubmodular (F o))
    (hd : Disjoint (A i) (A j)) (hc : ∀ o ∈ S, 0 < cell A (F o) Q i j)
    {r : ℝ} (hx : ∑ o ∈ S, p o * splitMark (X o) (A i) x ≤ r)
    (hy : ∑ o ∈ S, p o * splitMark (X o) (A j) y ≤ r)
    {s d ω : ℝ} (hs : 0 ≤ s) (hsd : s ≤ d)
    (hrel : (1 - ω) * d ≤ ∑ o ∈ S, p o * disagreement (X o) x y) :
    (1 - ω) * s - 4 * r ≤ ∑ o ∈ S, p o * (jump A (F o) (X o) Q i j * (2 * bit (X o) x - 1)) := by
  have hds : (1 - ω) * s ≤ ∑ o ∈ S, p o * disagreement (X o) x y := by
    rcases le_total 0 (1 - ω) with h | h
    · exact le_trans (mul_le_mul_of_nonneg_left hsd h) hrel
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h hs)
        (sum_nonneg fun o ho ↦ mul_nonneg (hp o ho) (abs_nonneg _))
  have he := mixed_error A S p F X hp hf hd hc hx hy
  rw [sub_le_iff_le_add]
  refine le_trans hds (le_trans ?_ (add_le_add le_rfl he))
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  intro o ho
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hp o ho)
  rw [disagreement_eq]
  have hab := abs_le.mp (le_refl |jump A (F o) (X o) Q i j - (bit (X o) x - bit (X o) y)|)
  by_cases hm : x ∈ X o
  · simp only [bit, ite_eq_left hm] at hab ⊢
    linarith only [hab.1]
  · simp only [bit, ite_eq_right hm] at hab ⊢
    linarith only [hab.2]

/-- Case (b). A unanimous moving atom always has the correct sign. When the
relative error is small it suffices to control the opposite split probability
in units of the actual distance. -/
theorem unanimous_moving_lower (hp : ∀ o ∈ S, 0 ≤ p o) (hf : ∀ o ∈ S, IsSubmodular (F o))
    (hd : Disjoint (A i) (A j)) (hc : ∀ o ∈ S, 0 < cell A (F o) Q i j)
    (hx : ∀ o ∈ S, X o ∩ A i = if x ∈ X o then A i else ∅)
    {s d ω : ℝ} (hs : 0 ≤ s) (hsd : s ≤ d) (hω : 0 ≤ ω)
    (hrel : (1 - ω) * d ≤ ∑ o ∈ S, p o * disagreement (X o) x y)
    (hy : ω ≤ 1 / 4 → ∑ o ∈ S, p o * splitMark (X o) (A j) y ≤ d / 4) :
    s / 2 - 2 * s * ω ≤ ∑ o ∈ S, p o * (jump A (F o) (X o) Q i j * (2 * bit (X o) x - 1)) := by
  rcases le_total ω (1 / 4) with h | h
  · have hu := sum_le_sum (s := S) fun o ho ↦ mul_le_mul_of_nonneg_left
      (moving_split_error A (hf o ho) (X o) hd y (hx o ho) (hc o ho)) (hp o ho)
    simp only [mul_add, sum_add_distrib] at hu
    linarith only [hu, hrel, hsd, hy h, mul_nonneg hs hω,
      mul_le_mul_of_nonneg_right h (hs.trans hsd)]
  · refine le_trans ?_ (sum_nonneg (s := S) (fun o ho ↦ mul_nonneg (hp o ho)
      (moving_sign A (hf o ho) (X o) hd (hx o ho) (hc o ho))))
    linarith only [mul_le_mul_of_nonneg_left h hs]

end Conditional

/-! ## Smoothing the two-sided signal

Average the centering term itself across a tile's row first. This retains the
disagreement indicator in the positive term. The cost of averaging the raw bit
is then paid only in local disagreements. -/

section Smoothing

/-- Rows are extended by zero to the same set of representatives. -/
structure Row {β : Type*} (V : Finset β) where
  coeff : β → ℝ
  nonneg : ∀ v ∈ V, 0 ≤ coeff v
  total : ∑ v ∈ V, coeff v = 1

namespace Row

variable {β : Type*} {V : Finset β} (R : Row V)

/-- A finite stochastic average. -/
def avg (g : β → ℝ) : ℝ := ∑ v ∈ V, R.coeff v * g v

theorem avg_const (c : ℝ) : R.avg (fun _ ↦ c) = c := by
  rw [avg, ← sum_mul, R.total, one_mul]

theorem avg_sub (g k : β → ℝ) :
    R.avg (fun v ↦ g v - k v) = R.avg g - R.avg k := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_mul (c : ℝ) (g : β → ℝ) :
    R.avg (fun v ↦ c * g v) = c * R.avg g := by
  rw [avg, avg, mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem avg_mono {g k : β → ℝ} (h : ∀ v ∈ V, g v ≤ k v) : R.avg g ≤ R.avg k :=
  sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (h v hv) (R.nonneg v hv)

theorem avg_between {g : β → ℝ} (h : ∀ v ∈ V, 0 ≤ g v ∧ g v ≤ 1) :
    0 ≤ R.avg g ∧ R.avg g ≤ 1 := by
  constructor
  · exact sum_nonneg fun v hv ↦ mul_nonneg (R.nonneg v hv) (h v hv).1
  · exact (R.avg_mono (k := fun _ ↦ 1) (fun v hv ↦ (h v hv).2)).trans_eq (R.avg_const 1)

theorem deviation (g : β → ℝ) (c : ℝ) :
    |R.avg g - c| ≤ R.avg (fun v ↦ |g v - c|) := by
  have he : R.avg g - c = R.avg (fun v ↦ g v - c) := by rw [avg_sub, avg_const]
  rw [he, avg, avg]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro v hv
  rw [abs_mul, abs_of_nonneg (R.nonneg v hv)]

theorem compare (S : Row V) {g : β → ℝ} (h : ∀ v ∈ V, 0 ≤ g v ∧ g v ≤ 1) :
    |R.avg g - S.avg g| ≤ ∑ v ∈ V, |R.coeff v - S.coeff v| := by
  rw [avg, avg, ← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro v hv
  rw [← sub_mul, abs_mul, abs_of_nonneg (h v hv).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (h v hv).2

end Row

variable {V : Finset α} (G H : Row V) (K : α → Row V)

/-- The smoothed centering term, prior to subtraction from the smoothed bit. -/
def center (X : Finset α) : ℝ := G.avg (fun v ↦ (K v).avg (bit X))

/-- Actual row average of the centered coefficients. -/
def smoothed (X : Finset α) : ℝ := G.avg (fun v ↦ bit X v - (K v).avg (bit X))

theorem center_range (X : Finset α) : 0 ≤ center G K X ∧ center G K X ≤ 1 :=
  G.avg_between fun v _ ↦ (K v).avg_between fun u _ ↦ ⟨bit_nonneg X u, bit_le_one X u⟩

theorem abs_smoothed_le (X : Finset α) : |smoothed G K X| ≤ 1 := by
  have hb := G.avg_between (g := bit X) fun v _ ↦ ⟨bit_nonneg X v, bit_le_one X v⟩
  have hc := center_range G K X
  rw [smoothed, Row.avg_sub, abs_sub_le_iff]
  exact ⟨(sub_le_self _ hc.1).trans hb.2, (sub_le_self _ hb.1).trans hc.2⟩

theorem smoothed_error (X : Finset α) (x : α) :
    |smoothed G K X - (bit X x - center G K X)| ≤ G.avg (disagreement X x) := by
  rw [smoothed, Row.avg_sub, center, sub_sub_sub_cancel_right]
  exact (G.deviation _ _).trans (G.avg_mono fun v _ ↦ le_of_eq (abs_sub_comm _ _))

variable (d : α → α → ℝ) {L ε : ℝ}

/-- The centering error is controlled deterministically on each bit vector.
The two smoothed rows need not have the same support. -/
theorem centers_close (X : Finset α) {x y : α} (hL : 0 ≤ L)
    (hK : ∀ i j, (∑ v ∈ V, |(K i).coeff v - (K j).coeff v|) ≤ L * d i j)
    (hx : G.avg (d x) ≤ ε) (hy : H.avg (d y) ≤ ε) :
    |center G K X - center H K X| ≤ L * (d x y + 2 * ε) := by
  have hbit (i j : α) : |(K i).avg (bit X) - (K j).avg (bit X)| ≤ L * d i j :=
    ((K i).compare (K j) (fun v _ ↦ ⟨bit_nonneg X v, bit_le_one X v⟩)).trans (hK i j)
  have hrow (R : Row V) (i : α) (hi : R.avg (d i) ≤ ε) :
      |center R K X - (K i).avg (bit X)| ≤ L * ε := by
    refine le_trans (R.deviation _ _) ?_
    refine le_trans (R.avg_mono (k := fun v ↦ L * d i v) ?_) ?_
    · intro v _
      rw [abs_sub_comm]
      exact hbit i v
    rw [Row.avg_mul]
    exact mul_le_mul_of_nonneg_left hi hL
  have hhy := hrow H y hy
  rw [abs_sub_comm] at hhy
  calc
    _ ≤ |center G K X - (K x).avg (bit X)| + |(K x).avg (bit X) - center H K X| :=
      abs_sub_le _ _ _
    _ ≤ L * ε + (L * d x y + L * ε) :=
      add_le_add (hrow G x hx) (le_trans (abs_sub_le _ _ _) (add_le_add (hbit x y) hhy))
    _ = _ := by ring

private theorem signed_axis {D a c b r : ℝ} (hD : |D| ≤ 1)
    (hc : 0 ≤ D * c) (hb : 1 / 2 ≤ b ∧ b ≤ 2) (he : |a - c| ≤ r) :
    D * c / 2 - 2 * r ≤ D * (a / b) := by
  have hb0 : 0 < b := by linarith only [hb.1]
  have hr : 0 ≤ r := (abs_nonneg _).trans he
  have hm : D * c / 2 ≤ D * c / b := by
    rw [le_div_iff₀ hb0]
    linarith only [mul_le_mul_of_nonneg_left hb.2 hc]
  have herror : |D * (a - c) / b| ≤ 2 * r := by
    rw [abs_div, abs_of_pos hb0, abs_mul, div_le_iff₀ hb0]
    have hu := mul_le_mul hD he (abs_nonneg _) zero_le_one
    linarith only [hu, mul_le_mul_of_nonneg_left hb.1 hr]
  rw [← mul_div_assoc]
  rw [mul_sub, sub_div] at herror
  linarith only [hm, (abs_le.mp herror).1]

private theorem abs_ratio {a b : ℝ} (ha : |a| ≤ 1) (hb : 1 / 2 ≤ b) : |a / b| ≤ 2 := by
  have hp : 0 < b := by linarith
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  linarith only [ha, hb]

private theorem signed_centers {x y a b σ : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : |a - b| ≤ 1 - σ) :
    0 ≤ (x - y) * (x - a) ∧ 0 ≤ (y - x) * (y - b) ∧
      σ * |x - y| ≤ (x - y) * (x - a) + (y - x) * (y - b) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
  · exact ⟨ha.1, hb.2, by linarith only [(abs_le.mp hc).1]⟩
  · exact ⟨ha.2, hb.1, by linarith only [(abs_le.mp hc).2]⟩

/-- Deterministic signal after smoothing and division by the two clock
denominators. At a selected scale take `σ = 1/2`, elsewhere take zero.
The estimate separates the two local row losses from the split-atom error. -/
theorem smoothed_signal (X : Finset α) (x y : α) (j : ℝ) {b c σ : ℝ}
    (hb : 1 / 2 ≤ b ∧ b ≤ 2) (hc : 1 / 2 ≤ c ∧ c ≤ 2)
    (hσ : |center G K X - center H K X| ≤ 1 - σ) :
    σ / 2 * disagreement X x y -
        2 * (G.avg (disagreement X x) + H.avg (disagreement X y)) -
        4 * |j - (bit X x - bit X y)| ≤
      j * (smoothed G K X / b - smoothed H K X / c) := by
  have hbits (u : α) : bit X u = 0 ∨ bit X u = 1 := by unfold bit; split <;> simp
  obtain ⟨hi, hj, hmain⟩ := signed_centers (hbits x) (hbits y)
    (center_range G K X) (center_range H K X) hσ
  have hleft := signed_axis (disagreement_le_one X x y) hi hb (smoothed_error G K X x)
  have hright := signed_axis (disagreement_le_one X y x) hj hc (smoothed_error H K X y)
  have htest : |smoothed G K X / b - smoothed H K X / c| ≤ 4 := by
    refine le_trans (abs_sub _ _) ?_
    linarith only [abs_ratio (abs_smoothed_le G K X) hb.1, abs_ratio (abs_smoothed_le H K X) hc.1]
  have hlast := mul_le_mul_of_nonneg_left htest (abs_nonneg (j - (bit X x - bit X y)))
  rw [← abs_mul] at hlast
  rw [disagreement]
  linarith only [hmain, hleft, hright, (abs_le.mp hlast).1]

variable (S : Finset Ω) (p : Ω → ℝ) (X : Ω → Finset α)

theorem row_disagreement {x : α} {ω : ℝ} (hω : 0 ≤ ω)
    (hrel : ∀ v ∈ V, ∑ o ∈ S, p o * disagreement (X o) x v ≤ (1 + ω) * d x v)
    (hg : G.avg (d x) ≤ ε) :
    ∑ o ∈ S, p o * G.avg (disagreement (X o) x) ≤ (1 + ω) * ε := by
  calc
    _ = G.avg (fun v ↦ ∑ o ∈ S, p o * disagreement (X o) x v) := by
      simp only [Row.avg, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
    _ ≤ G.avg (fun v ↦ (1 + ω) * d x v) := G.avg_mono hrel
    _ ≤ _ := by
      rw [Row.avg_mul]
      exact mul_le_mul_of_nonneg_left hg (add_nonneg zero_le_one hω)

/-- Expected two-sided signal conditional on a transcript. The row-error
budget is `ε`, and `η` bounds the internal tree lengths. It suffices that
the centering kernel be smooth on the selected scale. In particular, the
proof does not require an upper relative estimate for the selected pair
when paying for the centering terms. -/
theorem scale_lower (F : Ω → Finset α → ℝ) (hp : ∀ o ∈ S, 0 ≤ p o)
    (hf : ∀ o ∈ S, IsSubmodular (F o)) {Q : Finset α} {i j : ι}
    (hd : Disjoint (A i) (A j)) (hcell : ∀ o ∈ S, 0 < cell A (F o) Q i j)
    {x y : α} {ω t η b c : ℝ} (hω : 0 ≤ ω) (ht : 0 ≤ t)
    (hb : 1 / 2 ≤ b ∧ b ≤ 2) (hc : 1 / 2 ≤ c ∧ c ≤ 2) (hL : 0 ≤ L)
    (hK : ∀ i j, (∑ v ∈ V, |(K i).coeff v - (K j).coeff v|) ≤ L * d i j)
    (hG : G.avg (d x) ≤ ε) (hH : H.avg (d y) ≤ ε)
    (hscale : t ≤ d x y ∧ d x y < 2 * t → L * (2 * t + 2 * ε) ≤ 1 / 2)
    (hx : ∑ o ∈ S, p o * splitMark (X o) (A i) x ≤ (1 + ω) * η)
    (hy : ∑ o ∈ S, p o * splitMark (X o) (A j) y ≤ (1 + ω) * η)
    (hrel : (1 - ω) * d x y ≤ ∑ o ∈ S, p o * disagreement (X o) x y)
    (hrx : ∀ v ∈ V, ∑ o ∈ S, p o * disagreement (X o) x v ≤ (1 + ω) * d x v)
    (hry : ∀ v ∈ V, ∑ o ∈ S, p o * disagreement (X o) y v ≤ (1 + ω) * d y v) :
    (if t ≤ d x y ∧ d x y < 2 * t then (1 - ω) * t / 4 else 0) -
        (1 + ω) * (4 * ε + 16 * η) ≤
      ∑ o ∈ S, p o * (jump A (F o) (X o) Q i j *
        (smoothed G K (X o) / b - smoothed H K (X o) / c)) := by
  let σ : ℝ := if t ≤ d x y ∧ d x y < 2 * t then 1 / 2 else 0
  have hcenter (o : Ω) : |center G K (X o) - center H K (X o)| ≤ 1 - σ := by
    unfold σ
    split
    · rename_i hs
      have he := centers_close G H K d (X o) hL hK hG hH
      have hc' := mul_le_mul_of_nonneg_left (add_le_add_left hs.2.le (2 * ε)) hL
      linarith only [he, hc', hscale hs]
    · obtain ⟨hl, hu⟩ := center_range G K (X o)
      obtain ⟨hl', hu'⟩ := center_range H K (X o)
      rw [sub_zero, abs_sub_le_iff]
      exact ⟨(sub_le_self _ hl').trans hu, (sub_le_self _ hl).trans hu'⟩
  have hsignal :
      (if t ≤ d x y ∧ d x y < 2 * t then (1 - ω) * t / 4 else 0) ≤
        σ / 2 * ∑ o ∈ S, p o * disagreement (X o) x y := by
    unfold σ
    split
    · rename_i hs
      rcases le_total 0 (1 - ω) with h | h
      · linarith only [hrel, mul_le_mul_of_nonneg_left hs.1 h]
      · have hn : 0 ≤ ∑ o ∈ S, p o * disagreement (X o) x y :=
          sum_nonneg fun o ho ↦ mul_nonneg (hp o ho) (abs_nonneg _)
        linarith only [hn, mul_nonpos_of_nonpos_of_nonneg h ht]
    · simp
  have he := mixed_error A S p F X hp hf hd hcell hx hy
  have hleft := row_disagreement G d S p X hω hrx hG
  have hright := row_disagreement H d S p X hω hry hH
  calc
    _ ≤ σ / 2 * (∑ o ∈ S, p o * disagreement (X o) x y) -
          2 * ((∑ o ∈ S, p o * G.avg (disagreement (X o) x)) +
            ∑ o ∈ S, p o * H.avg (disagreement (X o) y)) -
          4 * (∑ o ∈ S, p o * |jump A (F o) (X o) Q i j - (bit (X o) x - bit (X o) y)|) := by
      linarith only [hsignal, he, hleft, hright]
    _ ≤ _ := by
      rw [← sum_add_distrib, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_le_sum ?_
      intro o ho
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left
          (smoothed_signal G H K (X o) x y (jump A (F o) (X o) Q i j) hb hc (hcenter o)) (hp o ho))
      ring


/-- The row average of the signed bits differs from the representative sign
by at most twice the row's mean disagreement. -/
theorem sign_row_error (Y : Finset α) (x : α) :
    |G.avg (fun v ↦ 2 * bit Y v - 1) - (2 * bit Y x - 1)| ≤
      2 * G.avg (disagreement Y x) := by
  rw [Row.avg_sub, Row.avg_mul, Row.avg_const, sub_sub_sub_cancel_right, ← mul_sub,
    abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact (G.deviation _ _).trans (G.avg_mono fun v _ ↦ le_of_eq (abs_sub_comm _ _))

/-- Apply either one-sided mixed-cell lower bound to the smoothed statistic.
The common clock denominator is fixed by the conditioning. -/
theorem one_sided_lower (F : Ω → Finset α → ℝ) (hp : ∀ o ∈ S, 0 ≤ p o)
    (hf : ∀ o ∈ S, IsSubmodular (F o)) {Q : Finset α} {i j : ι}
    (hd : Disjoint (A i) (A j)) {x : α} {ω b B : ℝ} (hω : 0 ≤ ω) (hb : 0 < b)
    (hG : G.avg (d x) ≤ ε)
    (hr : ∀ v ∈ V, ∑ o ∈ S, p o * disagreement (X o) x v ≤ (1 + ω) * d x v)
    (hraw : B ≤ ∑ o ∈ S, p o * (jump A (F o) (X o) Q i j * (2 * bit (X o) x - 1))) :
    (B - 2 * ((1 + ω) * ε)) / b ≤
      ∑ o ∈ S, p o * (jump A (F o) (X o) Q i j *
        (G.avg (fun v ↦ 2 * bit (X o) v - 1) / b)) := by
  have herr := row_disagreement G d S p X hω hr hG
  rw [div_le_iff₀ hb, sum_mul]
  refine le_trans (sub_le_sub hraw (mul_le_mul_of_nonneg_left herr
    (show (0 : ℝ) ≤ 2 by norm_num))) ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum ?_
  intro o ho
  rw [mul_assoc (p o) _ b, mul_assoc _ _ b, div_mul_cancel₀ _ hb.ne',
    mul_left_comm (2 : ℝ), ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (hp o ho)
  have he := sign_row_error G (X o) x
  have hu := mul_le_mul (abs_jump_le_one A (hf o ho) (X o) Q hd) he (abs_nonneg _) zero_le_one
  rw [← abs_mul, one_mul] at hu
  linarith only [(abs_le.mp hu).1]

end Smoothing

/-! ## Combining the dyadic scales for one probe law -/

/-- The half-open dyadic intervals count each transcript exactly once. -/
theorem dyadic_partition {s d : ℝ} (hs : 0 < s) (hd : s ≤ d) (n : ℕ) (c : ℝ) :
    (∑ j ∈ range n, if s * 2 ^ j ≤ d ∧ d < 2 * (s * 2 ^ j) then c else 0) =
      if d < s * 2 ^ n then c else 0 := by
  induction n with
  | zero => simp [not_lt.mpr hd]
  | succ n ih =>
    rw [sum_range_succ, ih, show s * 2 ^ (n + 1) = 2 * (s * 2 ^ n) by ring]
    by_cases h : d < s * 2 ^ n
    · have he : d < 2 * (s * 2 ^ n) := by linarith only [hs, hd, h]
      simp [h, he, not_le.mpr h]
    · simp [h, le_of_not_gt h]

private theorem geometric {q B : ℝ} (hq : 0 ≤ q) (hB : 0 ≤ B) (he : q * B + 1 ≤ B) (n : ℕ) :
    (∑ j ∈ range n, q ^ j) ≤ B := by
  induction n with
  | zero => simpa using hB
  | succ n ih =>
    rw [sum_range_succ', pow_zero]
    simp only [pow_succ', ← mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left ih hq) le_rfl).trans he

/-- Discounting scale `j` by `2⁻ʲ` cancels its signal scale. The same
nonnegative transcript cost `ω` is paid just once. -/
theorem transcript_lower {s d D ω : ℝ} {n : ℕ} (hs : 0 < s) (hd : s ≤ d)
    (hd' : d < s * 2 ^ n) (hD : 0 ≤ D) (hω : 0 ≤ ω) {Z : ℕ → ℝ}
    (hz : ∀ j ∈ range n,
      (if s * 2 ^ j ≤ d ∧ d < 2 * (s * 2 ^ j) then (1 - ω) * (s * 2 ^ j) / 4 else 0) -
        (1 + ω) * D ≤ Z j) :
    (1 - ω) * s / 4 - 2 * ((1 + ω) * D) ≤ ∑ j ∈ range n, (1 / 2 : ℝ) ^ j * Z j := by
  have hg := geometric (q := 1 / 2) (B := 2) (by norm_num) (by norm_num) (by norm_num) n
  have hp := dyadic_partition hs hd n ((1 - ω) * s / 4)
  rw [ite_eq_left hd'] at hp
  have hen := mul_nonneg (add_nonneg zero_le_one hω) hD
  refine le_trans (sub_le_sub hp.ge (mul_le_mul_of_nonneg_right hg hen)) ?_
  rw [sum_mul, ← sum_sub_distrib]
  refine sum_le_sum ?_
  intro j hj
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hz j hj)
    (pow_nonneg (by norm_num) j))
  rw [mul_sub]
  congr 1
  split
  · have he : (1 / 2 : ℝ) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
    calc
      _ = (1 - ω) * s / 4 * ((1 / 2 : ℝ) ^ j * 2 ^ j) := by rw [he, mul_one]
      _ = _ := by ring
  · rw [mul_zero]

theorem discounted_lower (S : Finset Ω) {p d ω : Ω → ℝ} {s D : ℝ} {n : ℕ}
    (hp : ∀ o ∈ S, 0 ≤ p o) (hp1 : ∑ o ∈ S, p o = 1)
    (hω : ∀ o ∈ S, 0 ≤ ω o) (hmean : ∑ o ∈ S, p o * ω o ≤ 1 / 4)
    (hs : 0 < s) (hD : 0 ≤ D) (hd : ∀ o ∈ S, s ≤ d o ∧ d o < s * 2 ^ n)
    {Z : ℕ → Ω → ℝ}
    (hz : ∀ j ∈ range n, ∀ o ∈ S,
      (if s * 2 ^ j ≤ d o ∧ d o < 2 * (s * 2 ^ j) then (1 - ω o) * (s * 2 ^ j) / 4 else 0) -
        (1 + ω o) * D ≤ Z j o) :
    3 * s / 16 - 4 * D ≤
      ∑ j ∈ range n, (1 / 2 : ℝ) ^ j * ∑ o ∈ S, p o * Z j o := by
  calc
    _ ≤ (1 - ∑ o ∈ S, p o * ω o) * s / 4 - 2 * ((1 + ∑ o ∈ S, p o * ω o) * D) := by
      linarith only [mul_le_mul_of_nonneg_right hmean hs.le, mul_le_mul_of_nonneg_right hmean hD, hD]
    _ = ∑ o ∈ S, p o * ((1 - ω o) * s / 4 - 2 * ((1 + ω o) * D)) := by
      rw [← hp1, ← sum_sub_distrib, ← sum_add_distrib, sum_mul, sum_mul,
        div_eq_mul_inv, sum_mul, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ ↦ by rw [hp1]; ring
    _ ≤ ∑ o ∈ S, p o * ∑ j ∈ range n, (1 / 2 : ℝ) ^ j * Z j o := by
      refine sum_le_sum ?_
      intro o ho
      exact mul_le_mul_of_nonneg_left
        (transcript_lower hs (hd o ho).1 (hd o ho).2 hD (hω o ho)
          (Z := fun j ↦ Z j o) (fun j hj ↦ hz j hj o ho)) (hp o ho)
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem discounted_upper {n : ℕ} {M B δ : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    {U : ℕ → ℝ} (hu : ∀ j ∈ range n, M * U j ≤ B * (3 / 2) ^ j + M * δ) :
    M * (∑ j ∈ range n, (1 / 2 : ℝ) ^ j * U j) ≤ 4 * B + 2 * (M * δ) := by
  have hq := geometric (q := 3 / 4) (B := 4) (by norm_num) (by norm_num) (by norm_num) n
  have hr := geometric (q := 1 / 2) (B := 2) (by norm_num) (by norm_num) (by norm_num) n
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hq hB)
    (mul_le_mul_of_nonneg_right hr (mul_nonneg hM hδ)))
  rw [mul_sum, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro j hj
  rw [mul_left_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (hu j hj) (pow_nonneg (by norm_num) j)) ?_
  rw [mul_add, mul_left_comm _ B, ← mul_pow, show (1 / 2 : ℝ) * (3 / 2) = 3 / 4 by norm_num,
    mul_comm B]

/-- Finite dyadic combination. The law on transcripts and their relative
errors is shared by all scales. Here `M` is the mean normalized mass, `B`
is the first-scale upper budget, and `δ` is the upper error per unit mass.
The factor `(3/2)^j` allows the paper's smaller `(√2)^j` growth. The lower
error `D` can be taken to be `4 ε + 16 η` from `scale_lower`. -/
theorem combine_scales (S : Finset Ω) {p d ω : Ω → ℝ} {s D M B δ : ℝ} {n : ℕ}
    (hp : ∀ o ∈ S, 0 ≤ p o) (hp1 : ∑ o ∈ S, p o = 1)
    (hω : ∀ o ∈ S, 0 ≤ ω o) (hmean : ∑ o ∈ S, p o * ω o ≤ 1 / 4)
    (hs : 0 < s) (hD : 0 ≤ D) (hd : ∀ o ∈ S, s ≤ d o ∧ d o < s * 2 ^ n)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hsmall : 32 * (δ + 2 * D) ≤ s)
    {Z : ℕ → Ω → ℝ}
    (hlo : ∀ j ∈ range n, ∀ o ∈ S,
      (if s * 2 ^ j ≤ d o ∧ d o < 2 * (s * 2 ^ j) then (1 - ω o) * (s * 2 ^ j) / 4 else 0) -
        (1 + ω o) * D ≤ Z j o)
    (hup : ∀ j ∈ range n, M * (∑ o ∈ S, p o * Z j o) ≤ B * (3 / 2) ^ j + M * δ) :
    M * s ≤ 32 * B := by
  have hl := discounted_lower S hp hp1 hω hmean hs hD hd hlo
  have hu := discounted_upper (U := fun j ↦ ∑ o ∈ S, p o * Z j o) hM hB hδ hup
  have h := (mul_le_mul_of_nonneg_left hl hM).trans hu
  linarith only [h, mul_le_mul_of_nonneg_left hsmall hM]

end SFM.Pressure

end

