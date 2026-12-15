module
public import SFM.EpochCountsWindows
public import SFM.Budget

/-!
# Online bundles and the inverse-polynomial distance floor

Although an activation rank can be defined by minimization over the
whole path, the active bundles agree on any two paths with identical
past supports. The dyadic window comparison only needs the ordinary
birth distance between distinct labels and the prescribed lower
support radius.
-/

@[expose] public section
namespace SFM.EpochCounts
open Finset Budget CenterUpdate Layers
open scoped Classical
noncomputable section

variable {α ι : Type*} [Fintype α]

namespace Counter

private theorem first {C : Counter α} {P : ℕ → Prop} {t : ℕ} (ht : P t) :
    ∃ u ≤ t, P u ∧ (∀ v, v < u → ¬P v) ∧ C.rankOf P = (C.active u).card - 1 := by
  unfold rankOf
  split
  · next h =>
    exact ⟨_, Nat.find_min' h ht, Nat.find_spec h, fun v hv => Nat.find_min h hv, rfl⟩
  · next h => exact (h ⟨t, ht⟩).elim

theorem same_rank {C B : Counter α} {t : ℕ}
    (ha : ∀ u ≤ t, C.active u = B.active u) {i : α} (hi : i ∈ C.active t) :
    C.rank i = B.rank i := by
  have hb : i ∈ B.active t := by rw [← ha t le_rfl]; exact hi
  obtain ⟨u, hu, hiu, hmu, he⟩ := first (C := C) (P := fun v => i ∈ C.active v) hi
  obtain ⟨v, hv, hiv, hmv, he'⟩ := first (C := B) (P := fun v => i ∈ B.active v) hb
  have huv : u = v := by
    apply le_antisymm
    · exact le_of_not_gt fun h => hmu v h (by rw [ha v hv]; exact hiv)
    · exact le_of_not_gt fun h => hmv u h (by rw [← ha u hu]; exact hiu)
  rw [rank, he, ha u hu, huv, rank, he']

theorem from_past {C B : Counter α} {t : ℕ} (howners : C.owner = B.owner)
    (hs : ∀ u ≤ t, C.support u = B.support u) (k : Fin (height α)) :
    C.bundle t k = B.bundle t k := by
  have ha (u : ℕ) (hu : u ≤ t) : C.active u = B.active u := by
    simp only [active, howners, hs u hu]
  ext i
  by_cases hi : i ∈ C.active t
  · simp only [bundle, mem_filter, ha t le_rfl, same_rank ha hi]
  · have hb : i ∉ B.active t := by rw [← ha t le_rfl]; exact hi
    exact iff_of_false (fun h => hi ((C.rank_lt _ _).mp (block_before (mem_filter.mp h).2.2)))
      (fun h => hb ((B.rank_lt _ _).mp (block_before (mem_filter.mp h).2.2)))

end Counter

variable {D : α → α → ℝ} {n : ℕ} {s : Scale}

/-- The direct sparse length is always between the endpoints of the
padded scale list when it is used for distinct birth representatives. -/
theorem direct_floor (hn : s.n = n) {r d : ℝ}
    (hr : s.p (-16000256) / 2 ≤ r) (hd : s.p (-32000032) ≤ d) (x : ℝ) :
    8 / (n : ℝ)^3 ≤ r * d + |x| / 16 := by
  have hp := s.positive (-16000256)
  have hp' := s.positive (-32000032)
  have h₁ := mul_le_mul hr hd (s.nn _) (by linarith only [hr,hp])
  rw [div_mul_eq_mul_div, s.mul] at h₁
  have h₂ : 8 / (n:ℝ)^3 = 8 * s.p (-96000000) := by
    rw [← hn, ← s.unit, pow_succ, sq, s.mul, s.mul, div_eq_iff
      (s.positive _).ne', mul_assoc, s.mul]
    rw [show (-96000000:ℤ) + (32000000 + 32000000 + 32000000) = 0 by decide,
      s.pzero, mul_one]
  rw [h₂]
  change s.p (-48000288) / 2 ≤ _ at h₁
  linarith only [s.step_le (show (-96000000:ℤ) < -48000288 by decide),
    s.nn (-96000000), h₁, abs_nonneg x]

theorem direct_ceiling {r d x y : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 8)
    (hd : d ≤ 1) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    r * d + |x - y| / 16 ≤ 16 := by
  have h : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith only [mul_le_of_le_one_right hr hd, hr', h]

omit [Fintype α] in
/-- Positive contracted distances inherit any lower bound on distinct
direct distances. -/
theorem contracted_floor (hd : IsPseudometric D) {w : ℝ}
    (hl : ∀ i j, i ≠ j → w ≤ D i j)
    {O : Finset α} (ho : O.Nonempty) (i j : α)
    (hp : 0 < shortcut D (fun y => O.inf' ho (D y)) i j) :
    w ≤ shortcut D (fun y => O.inf' ho (D y)) i j := by
  have hi : i ≠ j := by
    intro he
    exact (hp.trans_le (min_le_left _ _)).ne (by rw [he, hd.self])
  obtain ⟨x,_,hx⟩ := exists_mem_eq_inf' ho (D i)
  obtain ⟨y,_,hy⟩ := exists_mem_eq_inf' ho (D j)
  unfold shortcut at hp ⊢
  dsimp only at hp ⊢
  rw [hx, hy] at hp ⊢
  refine le_min (hl i j hi) ?_
  by_cases h₁ : i = x
  · by_cases h₂ : j = y
    · have hh := hp.trans_le (min_le_right _ _)
      rw [h₁, h₂, hd.self, hd.self, add_zero] at hh
      exact (lt_irrefl _ hh).elim
    · exact (hl _ _ h₂).trans (le_add_of_nonneg_left (hd.nonneg _ _))
  · exact (hl _ _ h₁).trans (le_add_of_nonneg_right (hd.nonneg _ _))

variable [Fintype ι]

/-- The full sparse term, including exterior contraction, is controlled
by the actual list of live pieces. -/
theorem supports_bound {r : ℝ} {raw : α → α → ℝ}
    (P : Deck n D) {S : ℕ → Finset α} (hs : Monotone S)
    (G : Geometry α ι) (x : α → ℝ) (t : ℕ)
    (hr : P.Ready hs G x t) (hn : 2 ≤ n) (ha : s.n = n)
    (hr₀ : s.p (-16000256) / 2 ≤ r) (hr₁ : r ≤ 8)
    (hp : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hraw : IsPseudometric raw)
    (hd : ∀ i j, i ≠ j → s.p (-32000032) ≤ raw i j) (hu : ∀ i j, raw i j ≤ 1)
    (he : D = edge (fun i j => r * raw i j) x)
    (ho : ((S t)ᶜ).Nonempty) (i j : α) :
    shortcut D (fun y => ((S t)ᶜ).inf' ho (D y)) i j ≤
      32 * height α * G.metric x i j := by
  have hr' := (half_pos (s.positive (-16000256))).le.trans hr₀
  have hD : IsPseudometric D := by
    rw [he]
    apply edge_pseudo
    exact ⟨fun i => by rw [hraw.self, mul_zero], fun i j => by rw [hraw.symm],
      fun i j k => (mul_le_mul_of_nonneg_left (hraw.triangle i j k) hr').trans_eq
        (mul_add _ _ _)⟩
  refine P.comparison hs G x t hr hn hD _ (fun i y hy => inf'_le _ (mem_compl.mpr hy))
    i j (contracted_floor hD ?_ ho i j) ?_
  · intro y z h
    rw [he, edge]
    exact direct_floor ha hr₀ (hd y z h) _
  · rw [he, edge]
    exact direct_ceiling hr' hr₁ (hu i j) (hp i) (hp j)

end
end SFM.EpochCounts
