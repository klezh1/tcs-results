module

public import SFM.RepairRestriction

/-!
# Paid data on the chosen bin minor

The normalization term, all whole-bin count thresholds and all tie
thresholds are already paid. Any one further value on the normalized
bin can be read by a single original call. These are exactly the
measurements used for the partial-prefix calculation.
-/

@[expose] public section
namespace SFM.Repair.Phases.Scores

open Finset MeasuredSample PriceTransport
open scoped Classical
noncomputable section

variable {α ι β : Type} {Z : Type*} [Fintype α] [DecidableEq α]
  {s : Scores α (Signs Z)} {θ : ℝ} {b : ℕ} {e : ι ↪ α}
  {proj : Finset α → Finset β}

def binTable (s : Scores α (Signs Z)) (θ : ℝ) (b : ℕ) (e : ι ↪ α)
    (proj : Finset α → Finset β) (f : Table β) (U : Finset ι) :=
  f (proj (earlier (s.raw .bin θ) b ∪ U.map e)) - f (proj (earlier (s.raw .bin θ) b))

@[simp] theorem binTable_zero (s : Scores α (Signs Z)) (θ : ℝ) (b : ℕ) (e : ι ↪ α)
    (proj : Finset α → Finset β) (f : Table β) : s.binTable θ b e proj f ∅ = 0 := by
  simp [binTable]

theorem binTable_submodular [DecidableEq ι] (s : Scores α (Signs Z)) (θ : ℝ) (b : ℕ)
    (e : ι ↪ α) {f : Table β} (hf : IsSubmodular (f ∘ proj)) :
    IsSubmodular (s.binTable θ b e proj f) := by
  intro U V
  have h := hf (earlier (s.raw .bin θ) b ∪ U.map e) (earlier (s.raw .bin θ) b ∪ V.map e)
  simp only [Function.comp_apply] at h
  unfold binTable
  rw [map_inter, map_union, union_inter_distrib_left, union_union_distrib_left]
  linarith only [h]

variable [Fintype ι] [Fintype Z] [DecidableEq β] {history : History β}

theorem InBin.upper_paid (hb : s.InBin θ e b) (i₀ : ι)
    (h : s.Covers proj θ history.toFinset) (c : ℕ) :
    proj (earlier (s.raw .bin θ) b ∪ (CountSort.top (s.restrictCount θ e) c).map e) ∈
      history := by
  rw [hb.upper]
  have he := h .bin (e i₀) c
  rw [hb.mem] at he
  exact List.mem_toFinset.mp he

theorem InBin.base_paid (hb : s.InBin θ e b) (i₀ : ι)
    (h : s.Covers proj θ history.toFinset) : proj (earlier (s.raw .bin θ) b) ∈ history := by
  let k := s.restrictCount θ e
  let d := univ.sup k + 1
  have he : CountSort.top k d = ∅ := by
    ext i
    rw [CountSort.mem_top]
    have hi : k i ≤ univ.sup k := le_sup (mem_univ _)
    exact iff_of_false (by unfold d; omega) (notMem_empty _)
  have hx := hb.upper_paid i₀ h d
  rw [show CountSort.top (s.restrictCount θ e) d = ∅ from he, map_empty, union_empty] at hx
  exact hx

variable [Fintype β]

theorem InBin.htop (hb : s.InBin θ e b) (i₀ : ι)
    (h : s.Covers proj θ history.toFinset) (c : ℕ) :
    Measured history (fun f => s.binTable θ b e proj f (CountSort.top (s.restrictCount θ e) c)) :=
  (Measured.entry (hb.upper_paid i₀ h c)).sub (Measured.entry (hb.base_paid i₀ h))

theorem InBin.extend_one (hb : s.InBin θ e b) (i₀ : ι)
    (h : s.Covers proj θ history.toFinset) (P : Finset ι) :
    ∃ a, ∀ l : History β, history ⊆ l → a ∈ l →
      Measured l (fun f => s.binTable θ b e proj f P) :=
  ⟨proj (earlier (s.raw .bin θ) b ∪ P.map e), fun _ hl ha =>
    (Measured.entry ha).sub (Measured.entry (hl (hb.base_paid i₀ h)))⟩

variable [DecidableEq ι]

theorem InBin.hr (hb : s.InBin θ e b) (hp : Monotone s.plain)
    (h : s.Covers proj θ history.toFinset) (i : ι) (d : ℕ) :
    Measured history (fun f => s.binTable θ b e proj f
      (through (s.pos ∘ e) (s.restrictCount θ e) (s.pos (e i)) d)) := by
  have ha : proj (earlier (s.raw .bin θ) b ∪
      (through (s.pos ∘ e) (s.restrictCount θ e) (s.pos (e i)) d).map e) ∈ history := by
    rw [hb.tie hp]
    exact List.mem_toFinset.mp (h .tie (e i) d)
  exact (Measured.entry ha).sub (Measured.entry (hb.base_paid i h))

theorem InBin.partial_sum {γ : Type*} [LinearOrder γ] {r : ι ↪ γ} {P : Finset ι}
    (hb : s.InBin θ e b) (hm : Monotone s.plain)
    (h : s.Covers proj θ history.toFinset)
    (hs : ∀ i j, r i < r j → s.pos (e j) ≤ s.pos (e i))
    (hk : ∀ i j, r i < r j → s.pos (e i) = s.pos (e j) →
      s.restrictCount θ e j ≤ s.restrictCount θ e i)
    (hp : ∀ i ∈ P, ∀ j, r j < r i → j ∈ P)
    (hv : Measured history (fun f => s.binTable θ b e proj f P)) (c : ℕ) :
    Measured history (fun f => ∑ i ∈ P ∩ CountSort.top (s.restrictCount θ e) c,
      SignBase.greedyOn r (s.binTable θ b e proj f) univ i) :=
  measured_partial (site := s.pos ∘ e) hs hk hp hv (hb.hr hm h) c

end
end SFM.Repair.Phases.Scores
