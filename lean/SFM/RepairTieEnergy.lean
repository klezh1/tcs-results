module

public import SFM.RepairTieProjection
public import SFM.LiveProgressTieEnergy

/-!
# Charging the binary shifts in an actual tie

One auxiliary mask distinguishes the interior from the ignored
exterior. Its width in the padded table is zero. The remaining masks
are precisely the common-shift score masks on the birth carrier.
-/

@[expose] public section
namespace SFM.Repair.Tie

open Finset MeasuredSample Phases Phases.Scores Competitor
open scoped Classical
noncomputable section

variable {α β γ Z : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [LinearOrder γ] [Fintype Z] {s : Scores α (Signs Z)} {g : α → α} {v : Snapshot α Z}
  {proj : Finset α → Finset β} {θ : ℝ} {b : ℕ}

def live (s : Scores α (Signs Z)) (θ : ℝ) (b : ℕ) : Snapshot α Z :=
  s.entry .tie b (s.state (residue s.K θ))

omit [DecidableEq α] in
theorem live_inside (s : Scores α (Signs Z)) (θ : ℝ) (b : ℕ) (i : α) :
    inside (live s θ b i) ↔ s.pos i = b :=
  s.inside_entry .tie _ _ _

omit [DecidableEq α] in
theorem live_before (s : Scores α (Signs Z)) (θ : ℝ) (b : ℕ) (i : α) :
    before (live s θ b i) ↔ b < s.pos i :=
  s.before_entry .tie _ _ _

omit [DecidableEq α] in
theorem live_sig {i : α} (hi : inside (live s θ b i)) :
    sig (live s θ b) i = (s.localKey (s.state (residue s.K θ)) i).2 := by
  have he := (live_inside s θ b i).mp hi
  simp [sig, live, entry, place, he]

omit [DecidableEq α] in
theorem live_eq (hs : s.Balanced) (hl : 0 ≤ θ) (hu : θ ≤ 1)
    {i j : α} (hi : inside (live s θ b i)) (hj : inside (live s θ b j)) :
    sig (live s θ b) i = sig (live s θ b) j ↔
      ∀ a, i ∈ s.masks θ a ↔ j ∈ s.masks θ a := by
  rw [live_sig hi, live_sig hj, same_signature hs hl hu]

def tagged (s : Scores α (Signs Z)) (θ : ℝ) (b : ℕ) :
    Option (Signs Z × Fin (2*s.K)) → Finset α :=
  fun a => a.elim (domain (live s θ b)) (s.masks θ)

omit [DecidableEq α] in
theorem respects (e : α ↪ γ) (hs : s.Balanced) (hl : 0 ≤ θ) (hu : θ ≤ 1) (b : ℕ) :
    Mesh.Respects (tagged s θ b) (proxy e (live s θ b)) := by
  intro i j hm
  have he : inside (live s θ b i) ↔ inside (live s θ b j) := by
    simpa [tagged,domain] using hm none
  by_cases hi : inside (live s θ b i)
  · have hj := he.mp hi
    have hsig := (live_eq hs hl hu hi hj).mpr (fun a => hm (some a))
    exact proxy_eq _ _ (Prod.ext (hi.trans hj.symm) hsig)
  simp [proxy, hi, he.not.mp hi]

def Internal (g : α → α) (v : Snapshot α Z) :=
  ∀ i, inside (v i) → inside (v (g i))

omit [DecidableEq β] [Fintype Z] in
theorem domain_cut (hi : Internal g v) (f : Table β) :
    cutWidth (table g v proj f) (domain v) = 0 := by
  have h₁ : selection g v (domain v) = selection g v univ := by
    ext i
    simp only [selection, mem_union, mem_filter, mem_univ, and_true]
    exact or_congr_right ⟨And.left, fun hm => ⟨hm,
      mem_filter.mpr ⟨mem_univ _, hi i (mem_filter.mp hm).2⟩⟩⟩
  have h₂ : selection g v (domain v)ᶜ = selection g v ∅ := by
    ext i
    simp only [selection, mem_union, mem_filter, mem_compl, notMem_empty, and_false, or_false]
    exact or_iff_left fun hm => hm.2 (mem_filter.mpr ⟨mem_univ _, hi i (mem_filter.mp hm.1).2⟩)
  simp only [cutWidth, eval, h₁, h₂]
  ring

omit [DecidableEq β] in
theorem price_energy (e : α ↪ γ) (hs : s.Balanced) (hl : 0 ≤ θ) (hu : θ ≤ 1)
    (hi : Internal g (live s θ b)) {f : Table β} (hf : IsSubmodular (f ∘ proj)) :
    price e g (live s θ b) proj f ≤ 2 * (Mesh.depth α : ℝ) *
      (4 * (∑ m, cutWidth (table g (live s θ b) proj f) (s.masks θ m)) *
        Mesh.logFactor α) := by
  refine (Mesh.tie_charge _ e _ (respects e hs hl hu b)
    (submodular g _ proj hf) (normalized _ _ _ _)).trans_eq ?_
  rw [Fintype.sum_option, show tagged s θ b none = domain (live s θ b) by rfl,
    domain_cut hi, zero_add]
  rfl

end
end SFM.Repair.Tie
