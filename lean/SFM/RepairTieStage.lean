module

public import SFM.RepairTieActive

/-!
# One complete measured tie stage

The same cap is measurable, nonnegative and controlled by the
symmetric width energy. For each supported phase the discrete draw
recovers exactly the projected correction for that phase.
-/

@[expose] public section
namespace SFM.Repair.Tie

open Finset MeasuredSample Phases Phases.Scores SignBase CountSort LiveProgress
open scoped Classical
noncomputable section

variable {α β γ ι Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder γ]
    {p : α → ℕ} {p' : ι → ℕ} {z : Z → α → ℝ} {z' : Z → ι → ℝ}
    {g : α → α} {o : α → Option ι} {T n : ℕ} {θ δ : ℝ}
    {e : α ↪ γ} {u : ι ↪ α} {proj : Finset α → Finset β} {h : History β}
    (hc : (ordered (2^n) δ p z).Collapse (ordered (2^n) δ p' z') T o)
    (hsect : ∀ i, o (u i) = some i)
    (hg : ∀ a i, o a = some i → g a = u i)
    (hs : (ordered (2^n) δ p z).Balanced) (hl : 0 ≤ θ) (hu : θ ≤ 1)
    (hp : batch (ordered (2^n) δ p z) θ e g proj ⊆ h.toFinset)
    (hf : ∀ f, IsSubmodular f → IsSubmodular (f ∘ proj))

def capAt (e : α ↪ γ) (g : α → α) (s : Scores α (Signs Z)) (θ : ℝ)
    (proj : Finset α → Finset β) (p' : ι → ℕ) :=
  cap e g s θ proj (site p')

def correction (e : α ↪ γ) (g : α → α) (s : Scores α (Signs Z))
    (θ : ℝ) (proj : Finset α → Finset β) (τ : Scores ι (Signs Z)) (o : α → Option ι)
    (r : ι → Option ι) :=
  mix e g s θ proj (site τ.pos) (target e o (count (τ.masks θ))) o r

include hc hp hf in
theorem stage_paid (r : ι → Option ι) :
    let s := ordered (2^n) δ p z
    let t := ordered (2^n) δ p' z'
    Measured h (capAt e g s θ proj p') ∧
      Timed h (8 * Mesh.depth α + 4) (Mesh.correctionBits α + Fintype.card (Occupied p'))
        (discrete β (Bucket.Mark ι)) (correction e g s θ proj t o r) :=
  ⟨cap_paid (ready hc hp), mix_timed (ready hc hp) hf _ _ _⟩

include hf in
omit [DecidableEq ι] in
theorem nonnegative (e : α ↪ γ) (g : α → α) (s : Scores α (Signs Z)) (θ : ℝ)
    (p' : ι → ℕ) (f : Table β) (hsf : IsSubmodular f) :
    0 ≤ capAt e g s θ proj p' f :=
  PriceTransport.Marks.nonneg (fun i _ => weight_nn hf e g s θ (site p') f hsf i)

include hc hsect hg hs hl hu hp hf in
theorem stage_exact (ρ : ι → ℝ) {f : Table β} (hsub : IsSubmodular f) (j : ι) :
    let s := ordered (2^n) δ p z
    let t := ordered (2^n) δ p' z'
    let r := PriceTransport.Mesh.rep (u.trans e) ρ (score z' (center δ p')) n θ
    let F := quotient s T o proj f
    let k := count (t.masks θ)
    correction e g s θ proj t o r f (Bucket.value (capAt e g s θ proj p' f) j) =
      PriceTransport.Travel.group r (greedyOn (sorted (u.trans e) p') F univ) j -
      PriceTransport.Travel.group r (greedyOn (sorted (sorted (u.trans e) k) p') F univ) j :=
  mix_exact (ready hc hp) hf hc hsect hg (unique p') (every p') (interior hc) hsub
    (fun i => consistent hc (interior hc i).1 (interior hc i).2 hs hl hu (u.trans e) ρ) _ j

include hc hsect hg hs hf in
theorem stage_charge (hδ : 0 < δ) (e : α ↪ γ) (θ : ℝ) (hl : 0 ≤ θ) (hu : θ ≤ 1)
    {f : Table β} (hsub : IsSubmodular f) :
    let s := ordered (2^n) δ p z
    let F := quotient s T o proj f
    capAt e g s θ proj p' f ≤ (2 * inflation α) *
      Ties.energy (center δ p') z' F (tick δ ∘ site p') n θ := by
  dsimp only
  rw [capAt, cap_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (combined_price e _ hc (interior hc) hδ (fun a i hi => by rw [hg a i hi, hsect])
      hs (hf f hsub) hl hu) zero_le_two

end
end SFM.Repair.Tie
