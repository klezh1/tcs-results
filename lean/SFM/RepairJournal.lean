module

public import SFM.RepairBin
public import SFM.PriceTransportCountPolicy

/-!
# The count correction on the actual paid bin

The source order first breaks equal angles by the count and then by
a fixed priority. A repaired cache supplies all measurements for the
count correction. The only additional queries are at most three per
step of bisection, regardless of the history of repairs.
-/

@[expose] public section
namespace SFM.Repair.Phases.Scores

open Finset MeasuredSample PriceTransport
open scoped Classical
noncomputable section

variable {α ι β γ : Type} {Z : Type} [Fintype α] [DecidableEq α]
  [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Fintype Z] [LinearOrder γ]
  {s : Scores α (Signs Z)} {θ : ℝ} {b : ℕ} {e : ι ↪ α} {proj : Finset α → Finset β}
  {history : History β}

omit [Fintype α] [DecidableEq α] [Fintype Z] in
theorem ordered_plain_mono (K : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (p : α → ℕ) (z : Z → α → ℝ) :
    Monotone (ordered K δ p z).plain := by
  intro i j h
  exact add_le_add_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hδ)
      (by norm_num : (0 : ℝ) ≤ 4⁻¹)) _

def source (s : Scores α (Signs Z)) (θ : ℝ) (e : ι ↪ α) (priority : ι ↪ γ) :=
  CountSort.sorted (CountSort.sorted priority (s.restrictCount θ e)) (s.pos ∘ e)

theorem InBin.journal (hb : s.InBin θ e b) (hp : Monotone s.plain)
    (h : s.Covers proj θ history.toFinset) (i₀ : ι)
    {r : ι ↪ γ} (hs : ∀ i j, r i < r j → s.pos (e j) ≤ s.pos (e i))
    (hk : ∀ i j, r i < r j → s.pos (e i) = s.pos (e j) →
      s.restrictCount θ e j ≤ s.restrictCount θ e i) :
    CountMotion.Journal history r (s.pos ∘ e) (s.restrictCount θ e) (s.binTable θ b e proj) :=
  ⟨hs, hk, binTable_zero s θ b e proj, hb.hr hp h, hb.htop i₀ h, hb.extend_one i₀ h⟩

theorem InBin.source_journal (hb : s.InBin θ e b) (hp : Monotone s.plain)
    (h : s.Covers proj θ history.toFinset) (i₀ : ι) (priority : ι ↪ γ) :
    CountMotion.Journal history (s.source θ e priority) (s.pos ∘ e)
      (s.restrictCount θ e) (s.binTable θ b e proj) := by
  apply hb.journal hp h i₀
  · intro i j hij
    simp only [source, CountSort.sorted_lt, Function.comp_apply] at hij
    exact hij.elim le_of_lt (fun he => he.1.ge)
  · intro i j hij hsite
    simp only [source, CountSort.sorted_lt, Function.comp_apply, hsite, lt_self_iff_false,
      false_or, true_and] at hij
    exact hij.elim le_of_lt (fun he => he.1.ge)

variable {d : ℕ} (hb : s.InBin θ e b) (hp : Monotone s.plain)
  (h : s.Covers proj θ history.toFinset) (i₀ : ι) (priority : ι ↪ γ)
  (hpj : ∀ f, IsSubmodular f → IsSubmodular (f ∘ proj)) (hd : Fintype.card ι ≤ 2^d)
include hb hp h i₀ hpj hd

theorem InBin.compile :
    Compiles history (3*d) (discrete β (CountMotion.Mark ι))
      (CountMotion.draw (s.source θ e priority) (s.restrictCount θ e) (s.binTable θ b e proj)) :=
  (hb.source_journal hp h i₀ priority).compile
    (fun f hf => s.binTable_submodular θ b e (hpj f hf)) hd

theorem InBin.exact {f : Table β} (hf : IsSubmodular f) (i : ι) :
    let r := s.source θ e priority
    let k := s.restrictCount θ e
    let G := s.binTable θ b e proj
    CountMotion.draw r k G f (Bucket.value (CountMotion.cap r k G f) i) =
      SignBase.greedyOn r (G f) univ i - SignBase.greedyOn (CountSort.sorted r k) (G f) univ i :=
  (hb.source_journal hp h i₀ priority).exact
    (fun f hf => s.binTable_submodular θ b e (hpj f hf)) hd hf i

omit hb hp h i₀ hpj hd [Fintype β] [DecidableEq β] in
theorem cap_le (s : Scores α (Signs Z)) (θ : ℝ) (b : ℕ) (e : ι ↪ α)
    {f : Table β} (hf : IsSubmodular (f ∘ proj)) :
    let r := s.source θ e priority
    let G := s.binTable θ b e proj
    CountMotion.cap r (s.restrictCount θ e) G f ≤
      2 * CountSort.energy (s.restrictMasks θ e) (G f) (SignBase.greedyOn r (G f) univ) := by
  dsimp only
  rw [s.restrict_count_eq θ e]
  exact CountMotion.cap_le (s.source θ e priority) (s.binTable θ b e proj) (s.restrictMasks θ e)
    (s.binTable_submodular θ b e hf) (s.binTable_zero θ b e proj f)

end
end SFM.Repair.Phases.Scores
