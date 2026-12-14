module

public import SFM.TickClocks

/-!
# Charging selected matchings to clocks

A pair that has moved sufficiently since birth forces a tick at one of
its endpoints. Different epochs use disjoint transitions. Within an epoch
each label occurs in at most one selected pair. The resulting injection
into actual ticks is pathwise, so the selection may depend on the entire
hidden state and its transcript.
-/

@[expose] public section

namespace SFM.Ticks.History

open Finset Movement Resample

noncomputable section

variable {ι Ω T : Type*}

/-- A pair of labels with the birth of its epoch and the time of selection. -/
structure MatchedPair (ι : Type*) where
  left : ι
  right : ι
  birth : ℕ
  chosen : ℕ

def MatchedPair.endpoint (p : MatchedPair ι) (i : ι) : Prop :=
  i = p.left ∨ i = p.right

/-- The tick at transition `t` belongs to the interval `(birth, chosen]`. -/
def MatchedPair.uses (p : MatchedPair ι) (i : ι) (t : ℕ) : Prop :=
  p.endpoint i ∧ p.birth ≤ t ∧ t < p.chosen

/-- Epochs are indexed by their birth times. Pairs in the same epoch
can be selected at different times, but cannot share a label. -/
structure EpochMatching (S : Finset (MatchedPair ι)) : Prop where
  epochs : ∀ p ∈ S, ∀ q ∈ S, p.birth < q.birth → p.chosen ≤ q.birth
  matching : ∀ p ∈ S, ∀ q ∈ S, p.birth = q.birth →
    ∀ i, p.endpoint i → q.endpoint i → p = q

theorem EpochMatching.eq_of_overlap {S : Finset (MatchedPair ι)} (h : EpochMatching S)
    {p q : MatchedPair ι} (hp : p ∈ S) (hq : q ∈ S) {i : ι} {t : ℕ}
    (hu : p.uses i t) (hv : q.uses i t) : p = q := by
  obtain ⟨hi, hb, hc⟩ := hu
  obtain ⟨hj, hd, he⟩ := hv
  rcases lt_trichotomy p.birth q.birth with hlt | heq | hgt
  · exact False.elim (hc.not_ge ((h.epochs p hp q hq hlt).trans hd))
  · exact h.matching p hp q hq heq i hi hj
  · exact False.elim (he.not_ge ((h.epochs q hq p hp hgt).trans hb))

variable [Fintype Ω] (H : History Ω T)

/-- The birth distance is at least `δ`. The signed contrast has changed
by more than the fraction `η` of that distance before the horizon. -/
def Moved (X : ι → Ω → Bool) (N : ℕ) (δ η : ℝ) (a : Ω) (p : MatchedPair ι) : Prop :=
  p.birth ≤ p.chosen ∧ p.chosen ≤ N ∧
  δ ≤ (H.frame X p.birth a).d p.left p.right ∧
  η * (H.frame X p.birth a).d p.left p.right <
    |(H.frame X p.chosen a).b p.left p.right - (H.frame X p.birth a).b p.left p.right|

/-- A choice of scales needs to cover only the possible birth distances. -/
def Covers (scales : Finset ℝ) (δ : ℝ) : Prop :=
  (∀ D ∈ scales, 0 < D) ∧ ∀ x : ℝ, δ ≤ x → x ≤ 1 → ∃ D ∈ scales, x ≤ D ∧ D ≤ 2 * x

variable [Fintype ι]

private def tickEvents (X : ι → Ω → Bool) (N : ℕ) (scales : Finset ℝ) (r : ℝ) (a : Ω) :
    Finset (ℝ × ι × ℕ) :=
  (scales ×ˢ (univ ×ˢ range N)).filter fun e =>
    H.clock (clockExponent (Fintype.card ι)) e.1 r X e.2.1 e.2.2 a = 1

private theorem card_tickEvents (X : ι → Ω → Bool) (N : ℕ) (scales : Finset ℝ)
    (r : ℝ) (a : Ω) :
    (H.tickEvents X N scales r a).card =
      ∑ D ∈ scales, H.tickCount (clockExponent (Fintype.card ι)) D r X N a := by
  simp only [tickEvents, card_filter, sum_product, tickCount]

private theorem forced_tick (X : ι → Ω → Bool) {N : ℕ} {scales : Finset ℝ} {δ η : ℝ}
    (hc : Covers scales δ) (hη : 0 < η) (hη₁ : η ≤ 1) {a : Ω} (ha : 0 < H.μ.p a)
    {p : MatchedPair ι} (hp : H.Moved X N δ η a p) :
    ∃ e : H.tickEvents X N scales (η / 4) a, p.uses e.val.2.1 e.val.2.2 := by
  obtain ⟨hbc, hN, hlo, hmove⟩ := hp
  have hhi : (H.frame X p.birth a).d p.left p.right ≤ 1 :=
    Frame.ofWeights_distance_le X _ (kernel_nonneg H.μ (H.info p.birth) a)
      (kernel_total H.μ (H.info p.birth) ha).le _ _
  obtain ⟨D, hD, hd, htwice⟩ := hc.2 _ hlo hhi
  let s := clockExponent (Fintype.card ι)
  by_contra hnone
  have hsil (i : ι) (hi : p.endpoint i) (t : ℕ) (hb : p.birth ≤ t) (ht : t < p.chosen) :
      H.clock s D (η / 4) X i t a = 0 := by
    refine (H.clock_binary s D (η / 4) X i t a).resolve_right fun he => ?_
    have hmem : (D, i, t) ∈ H.tickEvents X N scales (η / 4) a :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hD, mem_product.mpr
        ⟨mem_univ i, mem_range.mpr (ht.trans_le hN)⟩⟩, he⟩
    exact hnone ⟨⟨(D, i, t), hmem⟩, hi, hb, ht⟩
  have hbound := H.pathwise X (hc.1 D hD) (by positivity : 0 < η / 4) (by linarith)
    (clockExponent_pos _) (clockExponent_suffices _) ha le_rfl hbc hd
    (hsil p.left (Or.inl rfl)) (hsil p.right (Or.inr rfl))
  exact hmove.not_ge (hbound.trans (by
    linarith only [mul_le_mul_of_nonneg_left htwice hη.le, mul_pos hη (hc.1 D hD)]))

/-- On each path the selected records inject into actual scale, label,
transition triples. This counts an endpoint tick at most once. -/
theorem matches_le_ticks (X : ι → Ω → Bool) {N : ℕ} {scales : Finset ℝ} {δ η : ℝ}
    (hc : Covers scales δ) (hη : 0 < η) (hη₁ : η ≤ 1) {a : Ω} (ha : 0 < H.μ.p a)
    {S : Finset (MatchedPair ι)} (hm : EpochMatching S)
    (hmoved : ∀ p ∈ S, H.Moved X N δ η a p) :
    S.card ≤ ∑ D ∈ scales, H.tickCount (clockExponent (Fintype.card ι)) D (η / 4) X N a := by
  rw [← H.card_tickEvents]
  have h (p : S) := H.forced_tick X hc hη hη₁ ha (hmoved p.val p.property)
  choose f hf using h
  refine card_le_card_of_injective (f := f) fun p q he => Subtype.ext ?_
  have hp := hf p
  rw [he] at hp
  exact hm.eq_of_overlap p.property q.property hp (hf q)

/-- The expected charge for any finite family of covering scales. -/
theorem expected_matches (X : ι → Ω → Bool) (N : ℕ) (S : Ω → Finset (MatchedPair ι))
    {scales : Finset ℝ} {δ η : ℝ} (hc : Covers scales δ) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hm : ∀ a, 0 < H.μ.p a → EpochMatching (S a))
    (hmoved : ∀ a, 0 < H.μ.p a → ∀ p ∈ S a, H.Moved X N δ η a p) :
    avg H.μ (fun a => ((S a).card : ℝ)) ≤
      (scales.card : ℝ) * 16 * (Fintype.card ι : ℝ) * clockFactor (Fintype.card ι) / η ^ 2 := by
  let s := clockExponent (Fintype.card ι)
  have hcst := H.expected_scales s X N (by positivity : 0 < η / 4) scales hc.1
  refine (le_trans (avg_mono H.μ ?_) hcst).trans ?_
  · intro a ha
    exact Nat.cast_le.mpr (H.matches_le_ticks X hc hη hη₁ ha (hm a ha) (hmoved a ha))
  · refine (mul_le_mul_of_nonneg_left (clock_budget (Fintype.card ι) (η / 4))
      (Nat.cast_nonneg scales.card)).trans_eq ?_
    ring

/-! ## Covering all birth distances above the inverse cubic floor -/

/-- Descending powers of two through the inverse cube of the upper
bound on the number of labels. -/
def dyadics (m : ℕ) : Finset ℝ :=
  (range (3 * clockExponent m ^ 2 + 1)).image fun j => (1 / 2 : ℝ) ^ j

private theorem bracket (K : ℕ) {x : ℝ} (hlo : (1 / 2 : ℝ) ^ K ≤ x) (hhi : x ≤ 1) :
    ∃ j, j ≤ K ∧ x ≤ (1 / 2 : ℝ) ^ j ∧ (1 / 2 : ℝ) ^ j ≤ 2 * x := by
  induction K with
  | zero =>
    rw [pow_zero] at hlo
    exact ⟨0, le_rfl, by simpa using hhi, by rw [pow_zero]; linarith⟩
  | succ K ih =>
    by_cases h : (1 / 2 : ℝ) ^ K ≤ x
    · obtain ⟨j, hj, h₁, h₂⟩ := ih h
      exact ⟨j, hj.step, h₁, h₂⟩
    · rw [pow_succ] at hlo
      exact ⟨K, Nat.le_succ _, (lt_of_not_ge h).le, by linarith⟩

theorem covers_dyadics {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    Covers (dyadics m) (1 / (n : ℝ) ^ 3) := by
  constructor
  · intro D hD
    obtain ⟨j, _, rfl⟩ := mem_image.mp hD
    positivity
  intro x hlo hhi
  have hpow : (n : ℝ) ≤ 2 ^ (clockExponent m ^ 2) := by
    exact_mod_cast hnm.trans (clockExponent_suffices m)
  have hmin : (1 / 2 : ℝ) ^ (3 * clockExponent m ^ 2) ≤ x := by
    rw [one_div_pow, Nat.mul_comm, pow_mul]
    exact (one_div_le_one_div_of_le (pow_pos (Nat.cast_pos.mpr hn) _)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hpow _)).trans hlo
  obtain ⟨j, hj, h₁, h₂⟩ := bracket _ hmin hhi
  exact ⟨_, mem_image.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩, h₁, h₂⟩

theorem dyadics_budget (m : ℕ) : (dyadics m).card * 16 ≤ clockFactor m := by
  let s := clockExponent m
  have hs : 1 ≤ s := clockExponent_pos m
  have hc : (dyadics m).card ≤ 3 * s ^ 2 + 1 := card_image_le.trans_eq (card_range _)
  have hpow := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := s)).le 2
  calc
    _ ≤ (3 * s ^ 2 + 1) * 16 := Nat.mul_le_mul_right _ hc
    _ ≤ 64 * (2 ^ s) ^ 2 := by nlinarith only [hpow, Nat.one_le_pow 2 s hs]
    _ = 2 ^ (6 + s * 2) := by rw [pow_add, pow_mul]; norm_num
    _ ≤ 2 ^ (38 * s) := Nat.pow_le_pow_right (by decide) (by omega)

/-- This factor also pays for the two fixed labels and all dyadic scales. -/
def matchingFactor (n : ℕ) := clockFactor (n + 2) ^ 3

theorem matchingFactor_small (k n : ℕ) (hn : 2 ^ ((38 * (3 * (k * 2)) + 1) ^ 2) < n) :
    matchingFactor n ^ k < n := by
  have hn₂ : 2 ≤ n := (Nat.one_le_pow _ _ (by decide)).trans_lt hn
  have h := clockFactor_small (3 * (k * 2)) (n + 2) (by omega)
  by_contra! hle
  have hp := Nat.pow_le_pow_left hle 2
  rw [matchingFactor, ← pow_mul, ← pow_mul] at hp
  exact h.not_ge ((show n + 2 ≤ n ^ 2 by nlinarith).trans hp)

private theorem matching_budget {n : ℕ} (hn : 1 ≤ n) :
    (dyadics (n + 2)).card * 16 * (n + 2) * clockFactor (n + 2) ≤ n * matchingFactor n := by
  have h₃ : 3 ≤ clockFactor (n + 2) := by
    have hs := clockExponent_pos (n + 2)
    exact (show 3 ≤ (2 : ℕ) ^ 2 by decide).trans
      (Nat.pow_le_pow_right (by decide) (show 2 ≤ 38 * clockExponent (n + 2) by omega))
  have hsize : n + 2 ≤ n * clockFactor (n + 2) :=
    (show n + 2 ≤ n * 3 by omega).trans (Nat.mul_le_mul_left n h₃)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (dyadics_budget _) hsize)).trans_eq
    (by unfold matchingFactor; ring)

/-- The matching application with `n` original labels and two fixed labels.
The selection times are arbitrary within each disjoint epoch. -/
theorem matching_application (X : ι → Ω → Bool) (N : ℕ) (S : Ω → Finset (MatchedPair ι))
    {n : ℕ} (hn : 1 ≤ n) (hsize : Fintype.card ι = n + 2) {η : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1)
    (hm : ∀ a, 0 < H.μ.p a → EpochMatching (S a))
    (hmoved : ∀ a, 0 < H.μ.p a → ∀ p ∈ S a, H.Moved X N (1 / (n : ℝ) ^ 3) η a p) :
    avg H.μ (fun a => ((S a).card : ℝ)) ≤ (n : ℝ) * matchingFactor n / η ^ 2 := by
  have hc := covers_dyadics hn (show n ≤ n + 2 by omega)
  have h := H.expected_matches X N S hc hη hη₁ hm hmoved
  rw [hsize] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  exact_mod_cast matching_budget hn

end

end SFM.Ticks.History
