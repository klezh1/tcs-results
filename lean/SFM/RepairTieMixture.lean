module

public import SFM.RepairTieMoment

/-!
# A single tie correction for all occupied positions

The cap is the sum of the measured absolute caps. A call selects
just one tie by this sum. Summing the signed moments over the fibers
recovers the full price difference, without a factor for the number
of occupied sites in the fresh draw.
-/

@[expose] public section
namespace SFM.Repair.Tie

open Finset MeasuredSample Phases Phases.Scores SignBase CountSort
open PriceTransport (realized)
open scoped Classical
noncomputable section

variable {α β γ κ ι Z W : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z] [Fintype W]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder γ] [LinearOrder κ]
    {s : Scores α (Signs Z)} {t : Scores ι (Signs Z)}
    {g : α → α} {o : α → Option ι} {T : ℕ} {θ : ℝ} {h : History β}
    {u : ι ↪ α} {e : α ↪ γ} {proj : Finset α → Finset β} {f : Table β}
    {w : W → ℕ} {r : ι → Option ι}

def target (e : α ↪ γ) (o : α → Option ι) (k : ι → ℕ) :=
  sorted e fun a => (o a).elim 0 k

omit [Fintype ι] [Fintype α] [DecidableEq α] [DecidableEq ι] [LinearOrder γ] in
theorem target_rank (e : α ↪ γ) (hu : ∀ i, o (u i) = some i) (k p : ι → ℕ) :
    rank u (target e o k) p = sorted (sorted (u.trans e) k) p := by
  ext i
  change toLex (OrderDual.toDual (p i), toLex (OrderDual.toDual ((o (u i)).elim 0 k), e (u i))) = _
  rw [hu]
  rfl

theorem fields {p : ι → ℕ} (hi : Function.Injective w) (hw : ∀ i, ∃ j, w j = p i)
    (r : ι → Option ι) (y : ι → ℝ) (j : ι) :
    (∑ a, fieldSum p (w a) r y j) = PriceTransport.Travel.group r y j := by
  simp only [fieldSum,PriceTransport.Travel.group,PriceTransport.Travel.pushed]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨a,ha⟩ := hw i
  rw [sum_eq_single a]
  · rw [ite_eq_left ha.symm]
  · exact fun b _ hb => ite_eq_right (fun h => hb (hi (h.symm.trans ha.symm)))
  · simp

def weight (e : α ↪ γ) (g : α → α) (s : Scores α (Signs Z)) (θ : ℝ)
    (proj : Finset α → Finset β) (w : W → ℕ) (i : W) (f : Table β) :=
  2 * price e g (live s θ (w i)) proj f

def mix (e : α ↪ γ) (g : α → α) (s : Scores α (Signs Z)) (θ : ℝ)
    (proj : Finset α → Finset β) (w : W → ℕ)
    (d : α ↪ κ) (o : α → Option ι) (r : ι → Option ι) :=
  PriceTransport.Marks.mix univ (weight e g s θ proj w)
    (fun i => draw s θ (w i) e d g o r proj)

def cap (e : α ↪ γ) (g : α → α) (s : Scores α (Signs Z)) (θ : ℝ)
    (proj : Finset α → Finset β) (w : W → ℕ) :=
  PriceTransport.Marks.total univ (weight e g s θ proj w)

omit [DecidableEq β] in
theorem cap_eq (e : α ↪ γ) (g : α → α) (s : Scores α (Signs Z)) (θ : ℝ)
    (proj : Finset α → Finset β) (w : W → ℕ) (f : Table β) :
    cap e g s θ proj w f = 2 * combined e g s w proj f θ := by
  simp only [cap, PriceTransport.Marks.total, weight, combined, mul_sum]

variable (hp : ∀ i, requests e g (live s θ (w i)) proj ⊆ h.toFinset)
    (hs : ∀ f, IsSubmodular f → IsSubmodular (f ∘ proj))

omit [Fintype W] in
theorem weight_nn (hs : ∀ f, IsSubmodular f → IsSubmodular (f ∘ proj))
    (e : α ↪ γ) (g : α → α) (s : Scores α (Signs Z)) (θ : ℝ) (w : W → ℕ)
    (f : Table β) (hf : IsSubmodular f) (i : W) :
    0 ≤ weight e g s θ proj w i f :=
  mul_nonneg zero_le_two (Mesh.charge_nonneg _ _ (submodular g _ _ (hs f hf)))

include hp

omit [Fintype W] in
theorem weight_paid (i : W) : Measured h (weight e g s θ proj w i) := by
  unfold weight
  simpa only [Nat.cast_ofNat] using Measured.mul_nat 2 (measured (hp i))

theorem cap_paid : Measured h (cap e g s θ proj w) :=
  PriceTransport.Marks.measured fun i _ => weight_paid hp i

include hs

omit [Fintype ι] [DecidableEq ι] in
theorem mix_paid (d : α ↪ κ) (o : α → Option ι) (r : ι → Option ι) :
    Compiles h (8 * Mesh.depth α + 4) (discrete β (Bucket.Mark ι))
      (mix e g s θ proj w d o r) :=
  PriceTransport.Marks.compile (fun i _ => weight_paid hp i)
    (fun f hf i _ => weight_nn hs e g s θ w f hf i)
    (fun i _ => project_paid (hp i) hs d _)

theorem mix_exact (hc : s.Collapse t T o) (hu : ∀ i, o (u i) = some i)
    (hg : ∀ a i, o a = some i → g a = u i)
    (hi : Function.Injective w) (hw : ∀ i, ∃ j, w j = t.pos i)
    (hb : ∀ i, 0 < w i ∧ w i < T)
    (hf : IsSubmodular f) (hr : ∀ i, Consistent (live s θ (w i)) (send o r))
    (k : ι → ℕ) (j : ι) :
    let F := quotient s T o proj f
    mix e g s θ proj w (target e o k) o r f (Bucket.value (cap e g s θ proj w f) j) =
      PriceTransport.Travel.group r (greedyOn (sorted (u.trans e) t.pos) F univ) j -
      PriceTransport.Travel.group r (greedyOn (sorted (sorted (u.trans e) k) t.pos) F univ) j := by
  dsimp only
  rw [mix, cap, PriceTransport.Marks.moment
    (v := fun i => draw s θ (w i) e (target e o k) g o r proj)
    (fun i _ => weight_nn hs e g s θ w f hf i)
    (fun i _ => realized (project_paid (hp i) hs (target e o k) _) hf)
    (realized (mix_paid hp hs (target e o k) o r) hf)]
  simp only [weight, fun i => single hc hu (hb i).1 (hb i).2 hg (hp i) hs hf (hr i)
    (target e o k) j, sum_sub_distrib, target_rank e hu, fields hi hw]
  rfl

end
end SFM.Repair.Tie
