module

public import SFM.RepairTieEmbedding
public import SFM.RepairTieRecords

/-!
# Exact contribution of a single projected tie

A correction from the original order to any other tie order gives
exactly the corresponding difference in the two live greedy prices.
All physical calls to initialize this sampler depend only on the
original order, the local signatures and the current atom classes.
-/

@[expose] public section
namespace SFM.Repair.Tie

open Finset MeasuredSample Phases Phases.Scores SignBase CountSort
open scoped Classical
noncomputable section

variable {α β γ κ ι Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder γ] [LinearOrder κ]
    {s : Scores α (Signs Z)} {t : Scores ι (Signs Z)}
    {g : α → α} {o : α → Option ι} {T b : ℕ} {θ : ℝ}
    {u : ι ↪ α} {e : α ↪ γ} {proj : Finset α → Finset β} {f : Table β}
    (hc : s.Collapse t T o) (hu : ∀ i, o (u i) = some i)

def send (o : α → Option ι) (r : ι → Option ι) (a : α) := (o a).bind r

def fieldSum (p : ι → ℕ) (b : ℕ) (r : ι → Option ι) (y : ι → ℝ) (j : ι) :=
  ∑ i, if p i = b then (if r i = some j then y i else 0) else 0

def rank (u : ι ↪ α) (e : α ↪ γ) (p : ι → ℕ) := sorted (u.trans e) p

include hc hu

theorem pull_greedy (e : α ↪ γ) (θ : ℝ) (b : ℕ) (r : ι → Option ι)
    (F : Table ι) (j : ι) :
    (∑ a, if output (live s θ b) (send o r) a = some j then
      greedyOn e (part t.pos b F ∘ via u) univ a else 0) =
    fieldSum t.pos b r (greedyOn (rank u e t.pos) F univ) j := by
  rw [← sum_subset (subset_univ (univ.map u)) (fun i _ hi => by
    rw [greedy_ignored u e _ hi, ite_self]), sum_map]
  refine sum_congr rfl fun i _ => ?_
  have he : inside (live s θ b (u i)) ↔ t.pos i = b :=
    (live_inside s θ b _).trans (congrArg (· = b) (hc.pos _ _ (hu i))).to_iff
  by_cases hi : t.pos i = b
  · rw [greedy_pull, greedy_part t.pos _ _ hi]
    simp [output, he, hi, send, hu, rank]
  simp [output, he, hi]

variable {h : History β} {r : ι → Option ι}
    (hb : 0 < b) (ht : b < T) (hg : ∀ a i, o a = some i → g a = u i)
    (hp : requests e g (live s θ b) proj ⊆ h.toFinset)
    (hs : ∀ f, IsSubmodular f → IsSubmodular (f ∘ proj))
include hb ht hg hp hs

def draw (s : Scores α (Signs Z)) (θ : ℝ) (b : ℕ) (e : α ↪ γ) (d : α ↪ κ)
    (g : α → α) (o : α → Option ι) (r : ι → Option ι) (proj : Finset α → Finset β) :=
  PriceTransport.Marks.project (send o r) (sample e g (live s θ b) proj d)

theorem single (hf : IsSubmodular f) (hr : Consistent (live s θ b) (send o r))
    (d : α ↪ κ) (j : ι) :
    let F := quotient s T o proj f
    draw s θ b e d g o r proj f (Bucket.value (2 * price e g (live s θ b) proj f) j) =
      fieldSum t.pos b r (greedyOn (rank u e t.pos) F univ) j -
      fieldSum t.pos b r (greedyOn (rank u d t.pos) F univ) j := by
  dsimp only
  rw [draw, project_exact hp hs d hf hr j]
  rw [actual_table u hc hb ht hg]
  have hd (p : Prop) [Decidable p] (x y : ℝ) :
      (if p then x - y else 0) = (if p then x else 0) - (if p then y else 0) := by
    by_cases h : p <;> simp [h]
  simp only [hd, sum_sub_distrib]
  rw [pull_greedy hc hu, pull_greedy hc hu]

end
end SFM.Repair.Tie
