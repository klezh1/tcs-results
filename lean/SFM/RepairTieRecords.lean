module

public import SFM.RepairTieEnergy

/-!
# Reusing tie samples through changes of the current atoms

A class assignment only enters the addressing rule on the interior
of its own tie. The previous address catalogue is therefore valid
even when many other classes have split, merged, or become pinned.
This is a pointwise statement, including on unreliable histories.
-/

@[expose] public section
namespace SFM.Repair.Tie

open Finset MeasuredSample Phases Phases.Scores
open scoped Classical
noncomputable section

variable {α β γ Z : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
  [LinearOrder γ] [Fintype Z] {s t : Scores α (Signs Z)} {g g' : α → α}
  {v : Snapshot α Z} {proj : Finset α → Finset β} {θ : ℝ} {b T D : ℕ}
  {e : α ↪ γ} {h : History β} {U : Finset α}

omit [Fintype Z] in
theorem stable (e : α ↪ γ) (he : ∀ i, inside (v i) → g i = g' i) :
    requests e g v proj = requests e g' v proj := by
  have ha : address g v proj = address g' v proj := by
    funext A
    change proj _ = proj _
    apply congrArg proj
    unfold selection
    apply congrArg (precedingSet v ∪ ·)
    apply filter_congr
    intro i hi
    rw [he i (mem_filter.mp hi).2]
  rw [requests, requests, ha]

def reader (Z : Type) (e : α ↪ γ) (g : α → α) (proj : Finset α → Finset β) :
    Reader α (Signs Z) (Finset β) := fun _ v => requests e g v proj

def stock (s : Scores α (Signs Z)) (e : α ↪ γ) (g : α → α) (proj : Finset α → Finset β) :=
  s.saved .tie (reader Z e g proj)

def batch (s : Scores α (Signs Z)) (θ : ℝ)
    (e : α ↪ γ) (g : α → α) (proj : Finset α → Finset β) :=
  s.atPhase .tie (reader Z e g proj) (residue s.K θ)

theorem contains (s : Scores α (Signs Z)) (θ : ℝ)
    (e : α ↪ γ) (g : α → α) (proj : Finset α → Finset β) (i : α) :
    requests e g (live s θ (s.pos i)) proj ⊆ batch s θ e g proj := by
  intro x hx
  exact mem_biUnion.mpr ⟨s.pos i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,hx⟩

theorem stock_paid (hp : stock s e g proj ⊆ h.toFinset) (θ : ℝ) (i : α) :
    requests e g (live s θ (s.pos i)) proj ⊆ h.toFinset :=
  (contains s θ e g proj i).trans ((s.available .tie (reader Z e g proj) _).trans hp)

theorem initial (s : Scores α (Signs Z)) (e : α ↪ γ) (g : α → α)
    (proj : Finset α → Finset β)
    (he : s.allEvents.card ≤ s.sites.card + Fintype.card (Signs Z) * (2 * s.sites.card + T)) :
    (stock s e g proj).card ≤
      (2 * s.sites.card + Fintype.card (Signs Z) * (2 * s.sites.card + T)) * cost α := by
  refine (s.saved_card .tie (reader Z e g proj) (P := cost α)
    (fun _ _ _ _ => calls _ _ _ _)).trans (Nat.mul_le_mul_right _ ?_)
  simp only [count]
  omega

theorem refresh (hs : Stable s t U)
    (hg : ∀ i ∉ U, g i = g' i)
    (hd : ∀ i ∈ U, displacement (s.pos i) (t.pos i) ≤ D)
    (hp : stock s e g proj ⊆ h.toFinset) (θ : ℝ) :
    (fresh h (batch t θ e g' proj)).length ≤ U.card * (D+1) * cost α := by
  let z := residue t.K θ
  let V := s.touched t U .tie z
  let r (a : ℕ) := requests e g' (t.entry .tie a (t.state z)) proj
  have hsub : (batch t θ e g' proj) \ (stock s e g proj) ⊆ V.biUnion r := by
    intro q hq
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hq
    obtain ⟨a,ha,hq⟩ := mem_biUnion.mp h₁
    by_cases hv : a ∈ V
    · exact mem_biUnion.mpr ⟨a,hv,hq⟩
    have he : ∀ i, inside (t.entry .tie a (t.state z) i) → g i = g' i := by
      intro i hi
      have hx : t.pos i = a := (t.inside_entry _ _ _ i).mp hi
      apply hg i
      intro hm
      apply hv
      refine mem_biUnion.mpr ⟨i,hm,?_⟩
      rw [← hx]
      exact mem_segment.mpr ⟨min_le_right _ _,le_max_right _ _⟩
    have hprev : requests e g (s.entry .tie a (s.state z)) proj =
        requests e g' (t.entry .tie a (t.state z)) proj := by
      rw [retained hs .tie z hv, stable e he]
    exact (h₂ ((s.available .tie (reader Z e g proj) z)
      (mem_biUnion.mpr ⟨a,old_name hs .tie z hv ha,by rw [reader, hprev]; exact hq⟩))).elim
  have hv : V.card ≤ U.card * (D+1) :=
    per_reader fun i hi => (segment_card _ _).le.trans (Nat.add_le_add_right (hd i hi) _)
  exact (fresh_bound hp).trans ((card_le_card hsub).trans
    ((per_reader (A := r) (fun _ _ => calls _ _ _ _)).trans (Nat.mul_le_mul_right _ hv)))

end
end SFM.Repair.Tie
