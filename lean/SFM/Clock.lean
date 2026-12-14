module

public import SFM.Interleave

/-!
# Finite clock identities for a moving list of tiles

A tile is a list of atom indices. For a fixed order of tiles, inserting a
second list at a threshold gives a step function of that threshold. Its
integral is computed by a finite sum of interval lengths times local slacks.
The two centered statistics are weighted sums of the same grid entries.

When two tiles tie, changing their order may change both statistics. Their
jumps cancel in a particular linear combination. The final estimates handle
a finite change of one time, including a step crossing several other times.
The identities hold pointwise before expectations or normalization. The final
budget theorem then takes finite weighted sums over inputs and windows.

For the continuous proof, this supplies the fixed-order slopes and the exact
tie cancellation needed before integration by parts. No derivative of an
integral, change of variables, or probability estimate is asserted here.
For the discrete version, the one-step residual bound covers crossings of
arbitrarily many peers. The summation over noise coordinates and the
estimates on the noise law are separate arguments.
-/

@[expose] public section

noncomputable section

namespace SFM.Clock

open Finset Interleave

variable {α ι : Type*} [DecidableEq α] (A : ι → Finset α) {f : Finset α → ℝ}

/-- Signed sum over the cells crossed by a moving tile `w`, with fixed opposite
list `v`. Each numerator is a mass times its normalized jump for disjoint atoms. -/
def tileJump (f : Finset α → ℝ) (X : Finset α) (v : List ι)
    (Q : Finset α) (w : List ι) : ℝ :=
  grid A (jumpNum A f X) Q w v

/-- Weight the tile jumps in their given order. Each prefix contains all
earlier tiles and the original prefix `P`. -/
def weighted (f : Finset α → ℝ) (X P : Finset α) (v : List ι)
    (t : List ι → ℝ) (ws : List (List ι)) : ℝ :=
  scan (cover A) (fun Q w ↦ t w * tileJump A f X v Q w) P ws

/-- Finite area between thresholds `x` and `M`, with `a` already to the left
of the inserted list. For nondecreasing times between `x` and `M`, these are
exactly the constant pieces of the insertion experiment. -/
def area (f : Finset α → ℝ) (X P : Finset α) (v : List ι) (t : List ι → ℝ)
    (M x : ℝ) (a : List ι) : List (List ι) → ℝ
  | [] => (M - x) * localSlack A f X P (a ++ v)
  | w :: ws =>
    (t w - x) * localSlack A f X P (a ++ v ++ (w ++ ws.flatten)) +
      area f X P v t M (t w) (a ++ w) ws

/-- Centered area of the insertion experiment. -/
def B₁ (f : Finset α → ℝ) (X P : Finset α) (v : List ι) (t : List ι → ℝ)
    (M : ℝ) (ws : List (List ι)) : ℝ :=
  area A f X P v t M (-M) [] ws -
    M * (localSlack A f X P (v ++ ws.flatten) + localSlack A f X P (ws.flatten ++ v))

/-- Difference of the two endpoint slacks, with the opposite list first and last. -/
def B₂ (f : Finset α → ℝ) (X P : Finset α) (v : List ι) (ws : List (List ι)) : ℝ :=
  localSlack A f X P (v ++ ws.flatten) - localSlack A f X P (ws.flatten ++ v)

theorem cover_tiles (ws : List (List ι)) : cover (cover A) ws = cover A ws.flatten := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [cover, List.flatten_cons, cover_append, ih]

/-- The change at one threshold depends only on the tile's full prefix. -/
theorem insertion_change (f : Finset α → ℝ) (X P : Finset α) (v a w b : List ι) :
    localSlack A f X P (a ++ v ++ (w ++ b)) - localSlack A f X P (a ++ w ++ v ++ b) =
      tileJump A f X v (P ∪ cover A a) w := by
  have he : cover A (v ++ w) = cover A (w ++ v) := by rw [cover_append, cover_append, union_comm]
  have h := localSlack_block_change A f X P a b he
  rw [localSlack_swap] at h
  simpa only [tileJump, List.append_assoc] using h

theorem area_telescopes (f : Finset α → ℝ) (X P : Finset α) (v : List ι)
    (t : List ι → ℝ) (M x : ℝ) (a : List ι) (ws : List (List ι)) :
    area A f X P v t M x a ws + x * localSlack A f X P (a ++ v ++ ws.flatten) -
        M * localSlack A f X P (a ++ ws.flatten ++ v) =
      weighted A f X (P ∪ cover A a) v t ws := by
  unfold weighted
  induction ws generalizing x a with
  | nil =>
    simp only [area, List.flatten_nil, List.append_nil, scan]
    ring
  | cons w ws ih =>
    have hr := ih (t w) (a ++ w)
    rw [cover_append, ← Finset.union_assoc] at hr
    rw [area, List.flatten_cons, scan, ← hr, ← insertion_change A f X P v a w ws.flatten]
    simp only [List.append_assoc]
    ring

/-- The centered area is linear in the tile times while the order is fixed. -/
theorem B₁_eq_weighted (f : Finset α → ℝ) (X P : Finset α) (v : List ι)
    (t : List ι → ℝ) (M : ℝ) (ws : List (List ι)) :
    B₁ A f X P v t M ws = weighted A f X P v t ws := by
  have h := area_telescopes A f X P v t M (-M) [] ws
  simp only [List.nil_append, cover, union_empty] at h
  rw [B₁, ← h]
  ring

/-- The endpoint difference is the same sum with all coefficients one. -/
theorem B₂_eq_weighted (f : Finset α → ℝ) (X P : Finset α) (v : List ι) (ws : List (List ι)) :
    B₂ A f X P v ws = weighted A f X P v (fun _ ↦ 1) ws := by
  unfold B₂ weighted
  rw [localSlack_swap]
  induction ws generalizing P with
  | nil => simp [scan]
  | cons w ws ih =>
    rw [List.flatten_cons, grid_append_left, ih, scan, one_mul, tileJump]

theorem abs_tileJump_le (hf : IsSubmodular f) (X Q : Finset α) {v w : List ι}
    (h : Disjoint (cover A w) (cover A v)) :
    |tileJump A f X v Q w| ≤ mass f Q (cover A w) (cover A v) := by
  rw [tileJump, ← localSlack_swap]
  exact abs_localSlack_swap_le A hf X Q h

/-- A single bound on the whole rectangle pays for every tile simultaneously. -/
theorem abs_weighted_le (hf : IsSubmodular f) (X P : Finset α) {v : List ι}
    {ws : List (List ι)} (hd : Disjoint (cover A ws.flatten) (cover A v))
    {t : List ι → ℝ} {M : ℝ} (ht : ∀ w ∈ ws, |t w| ≤ M) :
    |weighted A f X P v t ws| ≤ M * mass f P (cover A ws.flatten) (cover A v) := by
  unfold weighted
  induction ws generalizing P with
  | nil => simp [scan, cover]
  | cons w ws ih =>
    rw [List.flatten_cons, cover_append, disjoint_union_left] at hd
    rw [scan, List.flatten_cons, cover_append, mass_union_left, mul_add]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ (ih _ hd.2
      (fun q hq ↦ ht q (List.mem_cons_of_mem _ hq))))
    rw [abs_mul]
    exact mul_le_mul (ht w List.mem_cons_self) (abs_tileJump_le A hf X _ hd.1)
      (abs_nonneg _) (le_trans (abs_nonneg _) (ht w List.mem_cons_self))

/-- In particular this implies the paper's bound with coefficient `2M + 1`
for nonnegative `M`. -/
theorem variation_bound (hf : IsSubmodular f) (X P : Finset α) {v : List ι}
    {ws : List (List ι)} (hd : Disjoint (cover A ws.flatten) (cover A v))
    {t : List ι → ℝ} {M : ℝ} (ht : ∀ w ∈ ws, |t w| ≤ M) :
    |B₁ A f X P v t M ws| + |B₂ A f X P v ws| ≤
      (M + 1) * mass f P (cover A ws.flatten) (cover A v) := by
  rw [B₁_eq_weighted, B₂, add_mul, one_mul]
  exact add_le_add (abs_weighted_le A hf X P hd ht) (abs_localSlack_swap_le A hf X P hd)

/-! ## Cancellation at a tie -/

theorem weighted_append (f : Finset α → ℝ) (X P : Finset α) (v : List ι)
    (t : List ι → ℝ) (a b : List (List ι)) :
    weighted A f X P v t (a ++ b) =
      weighted A f X P v t a + weighted A f X (P ∪ cover A a.flatten) v t b := by
  unfold weighted
  rw [scan_append, cover_tiles]

theorem weighted_shift (f : Finset α → ℝ) (X P : Finset α) (v : List ι)
    (t : List ι → ℝ) (z : ℝ) (ws : List (List ι)) :
    weighted A f X P v (fun w ↦ t w - z) ws =
      weighted A f X P v t ws - z * weighted A f X P v (fun _ ↦ 1) ws := by
  unfold weighted
  induction ws generalizing P with
  | nil => simp [scan]
  | cons w ws ih =>
    rw [scan, ih, scan, scan]
    ring

theorem centered_eq_weighted (f : Finset α → ℝ) (X P : Finset α) (v : List ι)
    (t : List ι → ℝ) (M z : ℝ) (ws : List (List ι)) :
    B₁ A f X P v t M ws - z * B₂ A f X P v ws =
      weighted A f X P v (fun w ↦ t w - z) ws := by
  rw [B₁_eq_weighted, B₂_eq_weighted, weighted_shift]

/-- Reordering a contiguous block preserves the prefix of the suffix. -/
theorem weighted_block_change (f : Finset α → ℝ) (X P : Finset α) (v : List ι)
    (t : List ι → ℝ) (a b : List (List ι)) {r s : List (List ι)}
    (hc : cover A r.flatten = cover A s.flatten) :
    weighted A f X P v t (a ++ r ++ b) - weighted A f X P v t (a ++ s ++ b) =
      weighted A f X (P ∪ cover A a.flatten) v t r -
        weighted A f X (P ∪ cover A a.flatten) v t s := by
  simp only [weighted_append, List.flatten_append, cover_append, hc]
  ring

/-- The jump in the centered area at a tie is exactly the common time times
the jump in the endpoint difference. This holds even for a whole tied block
and assumes neither atom unanimity nor submodularity. -/
theorem tie_cancellation (f : Finset α → ℝ) (X P : Finset α) (v : List ι)
    (t : List ι → ℝ) (M z : ℝ) (a b : List (List ι)) {r s : List (List ι)}
    (hc : cover A r.flatten = cover A s.flatten)
    (hr : ∀ w ∈ r, t w = z) (hs : ∀ w ∈ s, t w = z) :
    B₁ A f X P v t M (a ++ r ++ b) - B₁ A f X P v t M (a ++ s ++ b) =
      z * (B₂ A f X P v (a ++ r ++ b) - B₂ A f X P v (a ++ s ++ b)) := by
  have hz (u : List (List ι)) (hu : ∀ w ∈ u, t w = z) :
      weighted A f X (P ∪ cover A a.flatten) v (fun w ↦ t w - z) u = 0 := by
    unfold weighted
    exact scan_eq_zero _ _ fun _ w hw ↦ by simp only [hu w hw, sub_self, zero_mul]
  have he := weighted_block_change A f X P v (fun w ↦ t w - z) a b hc
  rw [← centered_eq_weighted A f X P v t M z, ← centered_eq_weighted A f X P v t M z,
    hz r hr, hz s hs] at he
  linarith only [he]

/-- Varying one tile time without changing the order yields exactly that
tile's mixed cell sum times the change in time. -/
theorem fixed_order_change (f : Finset α → ℝ) (X P : Finset α) (v : List ι)
    {t t' : List ι → ℝ} (M : ℝ) {a b : List (List ι)} (w : List ι)
    (h : ∀ u ∈ a ++ b, t' u = t u) :
    B₁ A f X P v t' M (a ++ w :: b) - B₁ A f X P v t M (a ++ w :: b) =
      (t' w - t w) * tileJump A f X v (P ∪ cover A a.flatten) w := by
  have hsame (Q : Finset α) (l : List (List ι)) (hl : ∀ u ∈ l, t' u = t u) :
      weighted A f X Q v t' l = weighted A f X Q v t l := by
    unfold weighted
    exact scan_congr _ Q fun _ u hu ↦ by rw [hl u hu]
  rw [B₁_eq_weighted, B₁_eq_weighted, weighted_append, weighted_append,
    hsame P a (fun u hu ↦ h u (List.mem_append.mpr (.inl hu)))]
  have hb := hsame (P ∪ cover A a.flatten ∪ cover A w) b
    (fun u hu ↦ h u (List.mem_append.mpr (.inr hu)))
  unfold weighted at hb ⊢
  rw [scan, hb, scan]
  ring

/-! ## A finite time step, possibly crossing many peers -/

/-- A subinterval with its true prefix has mass at most that of the whole
rectangle. This follows by splitting off its two neighbors. -/
theorem interval_mass_le (hf : IsSubmodular f) (P : Finset α)
    {a u b : List (List ι)} {v : List ι}
    (hd : Disjoint (cover A (a ++ u ++ b).flatten) (cover A v)) :
    mass f (P ∪ cover A a.flatten) (cover A u.flatten) (cover A v) ≤
      mass f P (cover A (a ++ u ++ b).flatten) (cover A v) := by
  simp only [List.flatten_append, cover_append, disjoint_union_left] at hd
  rw [List.flatten_append, List.flatten_append, cover_append, cover_append,
    mass_union_left, mass_union_left]
  exact le_trans (le_add_of_nonneg_left (mass_nonneg hf _ hd.1.1))
    (le_add_of_nonneg_right (mass_nonneg hf _ hd.2))

/-- Centering all coefficients at `z` restricts the error from an order
change to the changed block, with no factor for the number of swaps. -/
theorem centered_block_bound (hf : IsSubmodular f) (X P : Finset α) {v : List ι}
    {t : List ι → ℝ} (M z : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (a b : List (List ι)) {r s : List (List ι)}
    (hc : cover A r.flatten = cover A s.flatten)
    (hr : ∀ w ∈ r, |t w - z| ≤ h) (hs : ∀ w ∈ s, |t w - z| ≤ h)
    (hd : Disjoint (cover A (a ++ s ++ b).flatten) (cover A v)) :
    |B₁ A f X P v t M (a ++ r ++ b) - B₁ A f X P v t M (a ++ s ++ b) -
        z * (B₂ A f X P v (a ++ r ++ b) - B₂ A f X P v (a ++ s ++ b))| ≤
      2 * h * mass f P (cover A (a ++ s ++ b).flatten) (cover A v) := by
  have hds : Disjoint (cover A s.flatten) (cover A v) := by
    simp only [List.flatten_append, cover_append, disjoint_union_left] at hd
    exact hd.1.2
  have hdr : Disjoint (cover A r.flatten) (cover A v) := hc.symm ▸ hds
  have hm := interval_mass_le A hf P hd
  have hu := abs_weighted_le A hf X (P ∪ cover A a.flatten) hdr (t := fun w ↦ t w - z) hr
  have hl := abs_weighted_le A hf X (P ∪ cover A a.flatten) hds (t := fun w ↦ t w - z) hs
  rw [hc] at hu
  have he := weighted_block_change A f X P v (fun w ↦ t w - z) a b hc
  rw [← centered_eq_weighted A f X P v t M z, ← centered_eq_weighted A f X P v t M z] at he
  rw [show ∀ x y p q : ℝ, x - y - z * (p - q) = (x - z * p) - (y - z * q)
      from fun x y p q ↦ by ring, he]
  refine le_trans (abs_sub _ _) (le_trans (add_le_add hu hl) ?_)
  rw [← two_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hh) (by norm_num)

/-- Change the time of `w` from `t w` to `t' w` while moving it past a list
`c` of peers whose times lie in that same interval. After subtracting the
upper-order tile contribution, the residual is bounded independently of
the number of peers. With no crossings, `fixed_order_change` gives zero. -/
theorem finite_step_bound (hf : IsSubmodular f) (X P : Finset α) {v : List ι}
    {t t' : List ι → ℝ} (M : ℝ) {a c b : List (List ι)} (w : List ι)
    (hw : t w ≤ t' w) (hfix : ∀ q ∈ a ++ c ++ b, t' q = t q)
    (hcross : ∀ q ∈ c, t w ≤ t q ∧ t q ≤ t' w)
    (hd : Disjoint (cover A (a ++ (w :: c) ++ b).flatten) (cover A v)) :
    let step := t' w - t w
    let old := a ++ (w :: c) ++ b
    let new := (a ++ c) ++ w :: b
    |B₁ A f X P v t' M new - B₁ A f X P v t M old -
        t' w * (B₂ A f X P v new - B₂ A f X P v old) -
        step * tileJump A f X v (P ∪ cover A (a ++ c).flatten) w| ≤
      2 * step * mass f P (cover A old.flatten) (cover A v) := by
  dsimp only
  have hc : cover A (c ++ [w]).flatten = cover A (w :: c).flatten := by
    simp [List.flatten_append, cover_append, union_comm]
  have hs (q : List ι) (hq : q ∈ w :: c) : |t q - t' w| ≤ t' w - t w := by
    obtain ⟨hl, hu⟩ : t w ≤ t q ∧ t q ≤ t' w := by
      rcases List.mem_cons.mp hq with rfl | hm
      · exact ⟨le_rfl, hw⟩
      · exact hcross q hm
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu)]
    exact sub_le_sub_left hl _
  have hr (q : List ι) (hq : q ∈ c ++ [w]) : |t q - t' w| ≤ t' w - t w :=
    hs q (by simpa [or_comm] using hq)
  have he := centered_block_bound A hf X P (t := t) M (t' w) (sub_nonneg.mpr hw) a b hc hr hs hd
  have hnew : a ++ (c ++ [w]) ++ b = a ++ c ++ w :: b := by simp [List.append_assoc]
  rw [hnew] at he
  rw [← fixed_order_change A f X P v M w hfix]
  convert he using 2
  ring

/-! ## A shared budget for the insertion orders -/

theorem area_nonneg (f : Finset α → ℝ) (X P : Finset α) (v a : List ι)
    {t : List ι → ℝ} {ws : List (List ι)} {x M : ℝ} (hx : x ≤ M)
    (hs : ws.Pairwise (fun w z ↦ t w ≤ t z)) (ht : ∀ w ∈ ws, x ≤ t w ∧ t w ≤ M)
    (hn : ∀ u b : List (List ι), u ++ b = ws →
      0 ≤ localSlack A f X P (a ++ u.flatten ++ v ++ b.flatten)) :
    0 ≤ area A f X P v t M x a ws := by
  induction ws generalizing x a with
  | nil =>
    rw [area]
    exact mul_nonneg (sub_nonneg.mpr hx) (by simpa using hn [] [] rfl)
  | cons w ws ih =>
    obtain ⟨hw, hs⟩ := List.pairwise_cons.mp hs
    obtain ⟨hl, hu⟩ := ht w List.mem_cons_self
    rw [area]
    refine add_nonneg (mul_nonneg (sub_nonneg.mpr hl) ?_)
      (ih _ hu hs (fun q hq ↦ ⟨hw q hq, (ht q (List.mem_cons_of_mem _ hq)).2⟩) ?_)
    · simpa using hn [] (w :: ws) rfl
    · intro u b he
      simpa only [List.flatten_cons, List.append_assoc] using
        hn (w :: u) b (by rw [List.cons_append, he])

variable {Ω : Type*}

/-- The expected area is bounded by the interval length times the largest
budget for any fixed insertion order. No independence from the input is
required of the individual slacks. -/
theorem area_budget (S : Finset Ω) (p : Ω → ℝ) (f : Ω → Finset α → ℝ)
    (X : Ω → Finset α) (P : Finset α) (v a : List ι)
    {t : List ι → ℝ} {ws : List (List ι)} {x M Λ : ℝ} (hx : x ≤ M)
    (hs : ws.Pairwise (fun w z ↦ t w ≤ t z)) (ht : ∀ w ∈ ws, x ≤ t w ∧ t w ≤ M)
    (hb : ∀ u b : List (List ι), u ++ b = ws →
      ∑ o ∈ S, p o * localSlack A (f o) (X o) P (a ++ u.flatten ++ v ++ b.flatten) ≤ Λ) :
    ∑ o ∈ S, p o * area A (f o) (X o) P v t M x a ws ≤ (M - x) * Λ := by
  induction ws generalizing x a with
  | nil =>
    have h := mul_le_mul_of_nonneg_left (hb [] [] rfl) (sub_nonneg.mpr hx)
    simpa only [area, List.flatten_nil, List.append_nil, mul_sum, mul_left_comm (M - x)] using h
  | cons w ws ih =>
    obtain ⟨hw, hs⟩ := List.pairwise_cons.mp hs
    obtain ⟨hl, hu⟩ := ht w List.mem_cons_self
    have hhead := mul_le_mul_of_nonneg_left (hb [] (w :: ws) rfl) (sub_nonneg.mpr hl)
    have htail := ih (a ++ w) hu hs
      (fun q hq ↦ ⟨hw q hq, (ht q (List.mem_cons_of_mem _ hq)).2⟩)
      (fun u b he ↦ by
        simpa only [List.flatten_cons, List.append_assoc] using
          hb (w :: u) b (by rw [List.cons_append, he]))
    have h := add_le_add hhead htail
    rw [show (t w - x) * Λ + (M - t w) * Λ = (M - x) * Λ by ring] at h
    simpa only [area, mul_add, List.flatten_nil, List.append_nil, List.flatten_cons,
      mul_sum, mul_left_comm (t w - x), sum_add_distrib] using h

/-- One window of the pressure budget. Finite weights may include normalization
and activation probabilities. The only input on expectations is a separate
bound for each deterministic insertion, with the same tile times throughout. -/
theorem clock_budget (S : Finset Ω) (p : Ω → ℝ) (hp : ∀ o ∈ S, 0 ≤ p o)
    (f : Ω → Finset α → ℝ) (X : Ω → Finset α) (P : Finset α) (v : List ι)
    {t : List ι → ℝ} {ws : List (List ι)} {M Λ : ℝ} (hM : 0 ≤ M)
    (hs : ws.Pairwise (fun w z ↦ t w ≤ t z)) (ht : ∀ w ∈ ws, -M ≤ t w ∧ t w ≤ M)
    (hn : ∀ o ∈ S, ∀ u b : List (List ι), u ++ b = ws →
      0 ≤ localSlack A (f o) (X o) P (u.flatten ++ v ++ b.flatten))
    (hb : ∀ u b : List (List ι), u ++ b = ws →
      ∑ o ∈ S, p o * localSlack A (f o) (X o) P (u.flatten ++ v ++ b.flatten) ≤ Λ) :
    ∑ o ∈ S, p o * (|B₁ A (f o) (X o) P v t M ws| + |B₂ A (f o) (X o) P v ws|) ≤
      (4 * M + 2) * Λ := by
  have hx := neg_le_self hM
  have ha := area_budget A S p f X P v [] hx hs ht
    (Λ := Λ) (fun u b he ↦ by simpa using hb u b he)
  have hl : ∑ o ∈ S, p o * localSlack A (f o) (X o) P (v ++ ws.flatten) ≤ Λ := by
    simpa using hb [] ws rfl
  have hr : ∑ o ∈ S, p o * localSlack A (f o) (X o) P (ws.flatten ++ v) ≤ Λ := by
    simpa using hb ws [] (List.append_nil _)
  have h := add_le_add ha
    (mul_le_mul_of_nonneg_left (add_le_add hl hr) (add_nonneg hM zero_le_one))
  rw [show (M - -M) * Λ + (M + 1) * (Λ + Λ) = (4 * M + 2) * Λ by ring,
    ← sum_add_distrib, mul_sum, ← sum_add_distrib] at h
  refine le_trans (sum_le_sum ?_) h
  intro o ho
  have ha' := area_nonneg A (f o) (X o) P v [] hx hs ht
    (fun u b he ↦ by simpa using hn o ho u b he)
  have hl' : 0 ≤ localSlack A (f o) (X o) P (v ++ ws.flatten) := by
    simpa using hn o ho [] ws rfl
  have hr' : 0 ≤ localSlack A (f o) (X o) P (ws.flatten ++ v) := by
    simpa using hn o ho ws [] (List.append_nil _)
  rw [← mul_add (p o), mul_left_comm (M + 1) (p o), ← mul_add (p o)]
  apply mul_le_mul_of_nonneg_left _ (hp o ho)
  unfold B₁ B₂
  refine le_trans (add_le_add (abs_sub _ _) (abs_sub _ _)) ?_
  rw [abs_of_nonneg ha', abs_of_nonneg (mul_nonneg hM (add_nonneg hl' hr')),
    abs_of_nonneg hl', abs_of_nonneg hr']
  exact le_of_eq (by ring)

theorem insertion_nonneg (hf : IsSubmodular f) (X P : Finset α) {v : List ι}
    {ws : List (List ι)} (hv : v.Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hw : ws.flatten.Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hd : Disjoint (cover A ws.flatten) (cover A v))
    (u b : List (List ι)) (he : u ++ b = ws) :
    0 ≤ localSlack A f X P (u.flatten ++ v ++ b.flatten) := by
  rw [← he, List.flatten_append] at hw hd
  rw [cover_append, disjoint_union_left] at hd
  obtain ⟨hu, hb, hub⟩ := List.pairwise_append.mp hw
  apply localSlack_nonneg A hf
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨hu, hv, ?_⟩, hb, ?_⟩
  · exact fun _ hi _ hj ↦ hd.1.mono (atom_subset_cover A hi) (atom_subset_cover A hj)
  · intro i hi j hj
    rcases List.mem_append.mp hi with hi | hi
    · exact hub i hi j hj
    · exact hd.2.symm.mono (atom_subset_cover A hi) (atom_subset_cover A hj)

/-- A maximum over all splits is attained, including either endpoint. -/
theorem best_split {β : Type*} (l : List β) (g : List β → List β → ℝ) :
    ∃ a b, a ++ b = l ∧ ∀ u w, u ++ w = l → g u w ≤ g a b := by
  induction l generalizing g with
  | nil =>
    refine ⟨[], [], rfl, ?_⟩
    intro u w he
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp he
    exact le_rfl
  | cons x l ih =>
    obtain ⟨a, b, ha, hb⟩ := ih (fun u w ↦ g (x :: u) w)
    have hmax (u w : List _) (he : u ++ w = x :: l) :
        g u w ≤ g [] (x :: l) ∨ g u w ≤ g (x :: a) b := by
      cases u with
      | nil => rw [List.nil_append] at he; exact .inl (le_of_eq (by rw [he]))
      | cons y u =>
        rw [List.cons_append, List.cons.injEq] at he
        rw [he.1]
        exact .inr (hb u w he.2)
    rcases le_total (g [] (x :: l)) (g (x :: a) b) with h | h
    · exact ⟨x :: a, b, by rw [List.cons_append, ha],
        fun u w he ↦ (hmax u w he).elim (fun e ↦ e.trans h) id⟩
    · exact ⟨[], x :: l, rfl,
        fun u w he ↦ (hmax u w he).elim id (fun e ↦ e.trans h)⟩

/-- Joint finite budget over windows. At fixed clocks, choose a maximizing
split for the expected slack in each window. The single hypothesis on
`Λ` applies to this deterministic tuple. No maximizing split depends on the
hidden input. For `M = 3` the coefficient is 14. -/
theorem common_clock_budget {κ : Type*} (I : Finset κ) (S : Finset Ω)
    (p : κ → Ω → ℝ) (hp : ∀ i ∈ I, ∀ o ∈ S, 0 ≤ p i o)
    (f : Ω → Finset α → ℝ) (hf : ∀ o ∈ S, IsSubmodular (f o)) (X : Ω → Finset α)
    (P : κ → Finset α) (v : κ → List ι) (ws : κ → List (List ι)) (t : κ → List ι → ℝ)
    {M Λ : ℝ} (hM : 0 ≤ M)
    (hv : ∀ i ∈ I, (v i).Pairwise (fun j k ↦ Disjoint (A j) (A k)))
    (hw : ∀ i ∈ I, (ws i).flatten.Pairwise (fun j k ↦ Disjoint (A j) (A k)))
    (hd : ∀ i ∈ I, Disjoint (cover A (ws i).flatten) (cover A (v i)))
    (hs : ∀ i ∈ I, (ws i).Pairwise (fun w z ↦ t i w ≤ t i z))
    (ht : ∀ i ∈ I, ∀ w ∈ ws i, -M ≤ t i w ∧ t i w ≤ M)
    (hb : ∀ u b : κ → List (List ι), (∀ i ∈ I, u i ++ b i = ws i) →
      ∑ i ∈ I, ∑ o ∈ S, p i o * localSlack A (f o) (X o) (P i)
        ((u i).flatten ++ v i ++ (b i).flatten) ≤ Λ) :
    ∑ i ∈ I, ∑ o ∈ S, p i o *
        (|B₁ A (f o) (X o) (P i) (v i) (t i) M (ws i)| +
          |B₂ A (f o) (X o) (P i) (v i) (ws i)|) ≤ (4 * M + 2) * Λ := by
  let g (i : κ) (u b : List (List ι)) :=
    ∑ o ∈ S, p i o * localSlack A (f o) (X o) (P i) (u.flatten ++ v i ++ b.flatten)
  choose u b hu hm using fun i ↦ best_split (ws i) (g i)
  have hsum : ∑ i ∈ I, g i (u i) (b i) ≤ Λ := hb u b (fun i _ ↦ hu i)
  have h := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 4 * M + 2 by linarith)
  rw [mul_sum] at h
  refine le_trans (sum_le_sum ?_) h
  intro i hi
  exact clock_budget A S (p i) (hp i hi) f X (P i) (v i) hM (hs i hi) (ht i hi)
    (fun o ho ↦ insertion_nonneg A (hf o ho) (X o) (P i) (hv i hi) (hw i hi) (hd i hi))
    (hm i)

end SFM.Clock

end

