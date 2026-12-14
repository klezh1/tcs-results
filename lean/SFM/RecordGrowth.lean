module
public import SFM.RecordBudget

/-!
# Insertions of rare latent symbols

On each child of the current transcript a deterministic recoding may use
the old record and one additional symbol. A ternary symbol suffices for
a signed difference, and a bit suffices for a change to a retention flag.
A batch can be serialized without another oracle query. The entropy cost
depends on the *expected number* of nondefault symbols, even when the
choice of which symbol to insert is adaptive.
-/

@[expose] public section
namespace SFM.Information
open Finset Real Resample Movement Ticks RecordEntropy
open scoped Classical
noncomputable section

variable {Ω T Y Z ι : Type*} [Fintype Ω] (H : History Ω T)
  (R : ℕ → Ω → Y) (E : ℕ → Ω → Z)

/-- The encoding may depend on the observed child transcript.
Agreement is only required on its posterior support. -/
def Appends : Prop :=
  ∀ t a, ∃ enc : Y × Z → Y, ∀ b, 0 < kernel H.μ (H.info (t+1)) a b →
      enc (R t b, E t b) = R (t+1) b

def changes (z : Z) (N : ℕ) := ∑ t ∈ range N, prob H.μ.p (fun a => E t a ≠ z)

theorem mean_changes (z : Z) (N : ℕ) :
    changes H E z N = avg H.μ (fun a => ∑ t ∈ range N, flag (fun b => E t b ≠ z) a) := by
  simp only [avg, changes, prob, mul_sum]
  rw [sum_comm]

variable [Fintype Y] [Fintype Z]

theorem insertion_le (z : Z) (hr : Appends H R E) {δ : ℝ} (hδ : 0 < δ) (t : ℕ) :
    inserted H R t ≤ (Fintype.card Z - 1 : ℝ) * δ +
      log (1/δ) * prob H.μ.p (fun b => E t b ≠ z) := by
  let τ := H.info (t+1)
  let A := (Fintype.card Z - 1 : ℝ) * δ
  let B := log (1/δ)
  have eq : (A + B * prob H.μ.p (fun b => E t b ≠ z)) =
      avg H.μ (fun a => A + B * prob (kernel H.μ τ a) (fun b => E t b ≠ z)) := by
    rw [avg_add, avg_const, avg_scale, avg_prob]
  rw [eq]
  apply avg_mono H.μ
  intro a ha
  obtain ⟨enc, he⟩ := hr t a
  have hp := kernel_nonneg H.μ τ a
  have ht := kernel_total H.μ τ ha
  have h := entropy_recode_le (R t) (E t) (R (t+1)) enc he hp ht
  have he' := entropy_rare (E t) z hp ht hδ
  rw [mul_comm _ (log (1 / δ))] at he'
  exact (sub_le_iff_le_add'.mpr h).trans he'

theorem inserted_total (z : Z) (hr : Appends H R E) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∑ t ∈ range N, inserted H R t ≤
      N * ((Fintype.card Z - 1 : ℝ) * δ) + log (1/δ) * changes H E z N := by
  refine (sum_le_sum (s := range N) fun t _ => insertion_le H R E z hr hδ t).trans_eq ?_
  simp only [changes, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]

/-- One scale. Start with a publicly constant record. -/
theorem growth_budget [Fintype ι] (z : Z) (hr : Appends H R E)
    {δ : ℝ} (hδ : 0 < δ) (N : ℕ) (y : Y) (h0 : ∀ a, R 0 a = y) (hg : Grows R)
    (u v : ι → Stop H) (hu : ∀ i a, (u i).time a ≤ (v i).time a)
    (hv : ∀ i a, (v i).time a ≤ N) (hd : Separate H u v) :
    ∑ i, avg H.μ (fun a => gain (frozen H R (u i))
      (kernel H.μ (u i).view a) (kernel H.μ (v i).view a)) ≤
    N * ((Fintype.card Z - 1 : ℝ) * δ) + log (1/δ) * changes H E z N := by
  have hs : stored H R 0 ≤ 0 := by
    rw [← avg_const H.μ 0]
    refine avg_mono H.μ ?_
    intro a ha
    rw [show R 0 = fun _ => y from funext h0]
    exact (entropy_const y (kernel_total H.μ (H.info 0) ha)).le
  refine (disjoint_budget H R u v N hg hu hv hd).trans ?_
  exact (add_le_of_nonpos_left hs).trans (inserted_total H R E z hr hδ N)

end
end SFM.Information
