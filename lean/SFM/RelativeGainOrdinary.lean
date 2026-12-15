module
public import SFM.RelativeGainJournal
public import SFM.FilterTrigger

/-!
# Motion along a stopped watch

The starting graph is complete at the start of the watch. Its signed
words control the disagreement and signed contrast jointly. The final
journal comparison already pays for the whole stopped transcript.
-/

@[expose] public section
namespace SFM.RelativeGain
open Finset Resample Movement Ticks Information
open scoped Classical
noncomputable section

variable {Ω T L U : Type*} [Fintype Ω] [Fintype L] [DecidableEq L] [Fintype U]
  {H : History Ω T} {X : L → Ω → Bool} {N : ℕ}
  (d : U → ℝ) (J : ∀ l, Journal H X N (d l)) (hd : ∀ l, 0 < d l)
  {b n : ℝ} (hb : 0 < b) (hn : 0 < n) (u v : Stop H) (hu : ∀ x, u.time x ≤ v.time x)
  {a : Ω} (ha : 0 < H.μ.p a) (hc : u.time a ≤ N) (hgraph : Registered d J u a)
  (hs : ∀ x : ℝ, 1 / n^3 ≤ x → x ≤ 2 → ∃ l, x ≤ d l ∧ d l ≤ 2 * x)
  (i j : L) (hf : 1 / n^3 ≤ prob (kernel H.μ u.view a) (fun x => X i x ≠ X j x))

include hd hb hn hu ha hc hgraph hs hf

theorem ordinary_pair :
    |prob (kernel H.μ v.view a) (fun x => X i x ≠ X j x) -
      prob (kernel H.μ u.view a) (fun x => X i x ≠ X j x)| +
    |contrast (fun _ => True) (X i) (X j) (kernel H.μ v.view a) -
      contrast (fun _ => True) (X i) (X j) (kernel H.μ u.view a)| ≤
    2 * (prob (kernel H.μ u.view a) (fun x => X i x ≠ X j x) *
      rate (2 * Journal.comparison d J b n u v a)) := by
  have h := ordinary_cover d J hd u ha hc hgraph hs i j hf
  have hp : 0 < kernel H.μ u.view a a := by
    simp only [kernel, ite_true]
    exact div_pos ha (mass_pos H.μ u.view ha)
  have hk := kernel_at_start u v hu ha v.view (fun _ _ _ _ _ _ => Iff.rfl) hp
  have hj : spent (startLaw u ha) v.view (Journal.startRecords d J hd u) a ≤
      Journal.comparison d J b n u v a := by
    rw [FilterTrigger.comparison_eq d J hd u v hu ha]
    exact spent_le_charge _ _ _ _ hb hn _
  have hm := joint _ _ _ _ _ _ hj h
  rw [hk] at hm
  simpa only [gap_eq, true_and, startLaw] using hm

theorem ordinary_motion :
    |prob (kernel H.μ v.view a) (fun x => X i x ≠ X j x) -
      prob (kernel H.μ u.view a) (fun x => X i x ≠ X j x)| ≤
    2 * (prob (kernel H.μ u.view a) (fun x => X i x ≠ X j x) *
      rate (2 * Journal.comparison d J b n u v a)) :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans
    (ordinary_pair d J hd hb hn u v hu ha hc hgraph hs i j hf)

end
end SFM.RelativeGain
