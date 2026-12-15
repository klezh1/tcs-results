module
public import SFM.RelativeGainJournal

/-!
# From a quiet test to simultaneous relative changes

The gain is computed with the ordinary law. The event G is held fixed until
the end of the test and can have zero posterior mass at some transcripts.
The relative multiplier is a function of the transcript alone.
-/

@[expose] public section
namespace SFM.RelativeGain
open Finset Real Resample Movement Ticks Information
open scoped Classical
noncomputable section

variable {Ω Y U L α : Type*} [Fintype Ω] (μ : Law Ω) (τ : Ω → Y)
    (G : Ω → Prop)

/-- The probability of disagreement at launch in the retained law. -/
def distance (X : α → Ω → Bool) (i j : α) :=
  gap G (X i) (X j) μ.p / prob μ.p G

/-- A transcript-measurable value extends to unavailable records by zero. -/
def readout (f : Ω → ℝ) (y : Y) : ℝ :=
  if h : ∃ x, τ x = y then f (Classical.choose h) else 0

theorem readout_eq (f : Ω → ℝ) (hf : ∀ x y, τ x = τ y → f x = f y) (a : Ω) :
    readout τ f (τ a) = f a := by
  have h : ∃ x, τ x = τ a := ⟨a, rfl⟩
  rw [readout, dite_eq_left h]
  exact hf _ _ (Classical.choose_spec h)

theorem readout_nonneg (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) (y : Y) :
    0 ≤ readout τ f y := by
  unfold readout
  split
  · exact hf _
  · exact le_rfl

/-- Joint control of the two orientations, the gap and the contrast.
There is no nonzero lower bound on an individual orientation. -/
structure Control (X : α → Ω → Bool) (r η : ℝ) (W : Y → ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ W y
  mean : retained μ G (fun a => W (τ a)) ≤ 4 * √η + 4 * η + 10 * r
  rare : ∀ E : Y → Prop, retained μ G (fun a => W (τ a) * flag (fun x => E (τ x)) a) ≤
    4 * √(η * retained μ G (flag (fun x => E (τ x)))) + 4 * η + 10 * r
  pair : ∀ a, 0 < prob (kernel μ τ a) G → ∀ i j,
    |gap G (X i) (X j) (kernel μ τ a) / prob (kernel μ τ a) G - distance μ G X i j| +
    |contrast G (X i) (X j) (kernel μ τ a) / prob (kernel μ τ a) G -
      contrast G (X i) (X j) μ.p / prob μ.p G| ≤ W (τ a) * distance μ G X i j
  side : ∀ a, 0 < prob (kernel μ τ a) G → ∀ i j o,
    |prob (kernel μ τ a) (oriented G (X i) (X j) o) / prob (kernel μ τ a) G -
      prob μ.p (oriented G (X i) (X j) o) / prob μ.p G| ≤
      distance μ G X i j * (W (τ a) / 2)

variable {Z : U → Type*} [Fintype U] [∀ l, Fintype (Z l)] [Fintype L]
  (X : L → Ω → Bool) (R : Records Ω U Z)

/-- Expected decrease at the current ordinary law with the words frozen. -/
def decrease (b n : ℝ) :=
  energy X R b n μ.p - avg μ (fun a => energy X R b n (kernel μ τ a))

theorem quiet {b n r C B : ℝ} (hb : 0 < b) (hn : 0 < n) (hC : 0 ≤ C)
    (hz : 1 / 2 ≤ prob μ.p G) (hr : 1 - prob μ.p G ≤ r)
    (hB : decrease μ τ X R b n ≤ B)
    (labels : α → L)
    (hcov : ∀ i j, LocalCover μ R G (X (labels i)) (X (labels j)) C) :
    ∃ W, Control μ τ G (fun i => X (labels i)) r (C * B) W := by
  let J := charge μ τ X R b n
  have hj (a : Ω) : spent μ τ (complete μ R) a ≤ J a := by
    rw [spent_eq]
    exact spent_le_charge μ τ X R hb hn a
  have hJt : ∀ a c, τ a = τ c → J a = J c :=
    fun _ _ he => charge_fiber μ τ X R b n he
  obtain ⟨W, hw, ht, hm, he⟩ :=
    simultaneous μ τ (complete μ R) G J hj hJt hC hz hr
  have hW := readout_eq τ W ht
  have hk : C * avg μ J ≤ C * B :=
    mul_le_mul_of_nonneg_left ((mean_charge μ τ X R b n).trans_le hB) hC
  have hbound (E : Y → Prop) :
      retained μ G (fun a => W a * flag (fun x => E (τ x)) a) ≤
        4 * √(C * B * retained μ G (flag (fun x => E (τ x)))) + 4 * (C * B) + 10 * r := by
    have hp : 0 ≤ retained μ G (flag (fun x => E (τ x))) := by
      refine div_nonneg (avg_nonneg _ ?_) (prob_nonneg μ.nonneg _)
      intro a
      unfold flag
      split <;> split <;> norm_num
    refine (he (fun a => E (τ a)) (fun a c h => by rw [h])).trans ?_
    have hs := sqrt_le_sqrt (mul_le_mul_of_nonneg_right hk hp)
    linarith only [hs, hk]
  refine ⟨readout τ W, readout_nonneg τ W hw, ?_, ?_, ?_, ?_⟩
  · have hfull : retained μ G (flag fun _ => True) = 1 := by
      simp only [retained, flag, ite_true, mul_one]
      exact div_self (show 0 < prob μ.p G by linarith).ne'
    simpa only [hW, flag, ite_true, mul_one, hfull] using hbound (fun _ => True)
  · intro E
    simp only [hW]
    exact hbound E
  · intro a ha i j
    rw [hW]
    exact (hm a ha _ _ (covered _ _ _ _ _ (hcov i j))).1
  · intro a ha i j o
    rw [hW]
    exact (hm a ha _ _ (covered _ _ _ _ _ (hcov i j))).2 o

section Journal
variable {T : Type*} [DecidableEq L] {H : History Ω T} {N : ℕ}
  {A : L → Ω → Bool} (d : U → ℝ) (J : ∀ l, Journal H A N (d l)) (hd : ∀ l, 0 < d l)

/-- No assumptions on unreached branches of the strategy. Every candidate
transcript at the launch, including ones never taken, has its own gain. -/
theorem journal_quiet {b n r γ C B : ℝ} (hb : 0 < b) (hn : 0 < n)
    (u : Stop H) {a : Ω} (ha : 0 < H.μ.p a)
    (hc : u.time a ≤ N) (hgraph : Registered d J u a)
    (hs : ∀ x : ℝ, 1 / n^3 ≤ x → x ≤ 2 → ∃ l, x ≤ d l ∧ d l ≤ 2 * x)
    (hr₀ : 1 / n^3 ≤ r) (hr₁ : r ≤ 2) (hg : Erasures d J u a r G)
    (hz : 1 / 2 ≤ prob (kernel H.μ u.view a) G)
    (hr : 1 - prob (kernel H.μ u.view a) G ≤ r)
    (hC : 2 ≤ C) (hγ : 2 * (γ + r) ≤ γ * C)
    (labels : α → L)
    (hf : ∀ i j, 0 < gap G (A (labels i)) (A (labels j)) (kernel H.μ u.view a) →
      γ ≤ gap G (A (labels i)) (A (labels j)) (kernel H.μ u.view a))
    (hB : decrease (startLaw u ha) τ A (Journal.startRecords d J hd u) b n ≤ B) :
    ∃ W, Control (startLaw u ha) τ G (fun i => A (labels i)) r (C * B) W :=
  quiet _ _ _ _ _ hb hn (by linarith) hz hr hB labels fun i j =>
    conditional_cover d J hd u ha hc hgraph hs hr₀ hr₁ G hg hr hC hγ _ _ (hf i j)

end Journal

end
end SFM.RelativeGain
