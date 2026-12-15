module

public import SFM.RepairTieTimed

/-!
# The global active representatives and the tie-local assignment
-/

@[expose] public section
namespace SFM.Repair.Tie

open Finset MeasuredSample Phases Phases.Scores SignBase CountSort LiveProgress
open scoped Classical
noncomputable section

variable {α β γ ι Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder γ]
    {p : α → ℕ} {p' : ι → ℕ} {z : Z → α → ℝ} {z' : Z → ι → ℝ}
    {g : α → α} {o : α → Option ι} {T b n : ℕ} {θ δ : ℝ}
    (hc : (ordered (2^n) δ p z).Collapse (ordered (2^n) δ p' z') T o)
    (hb : 0 < b) (ht : b < T)
    (hs : (ordered (2^n) δ p z).Balanced) (hl : 0 ≤ θ) (hu : θ ≤ 1)

include hc hb ht hs hl hu in
omit [DecidableEq α] [DecidableEq ι] in
theorem consistent (e : ι ↪ γ) (ρ : ι → ℝ) :
    Consistent (live (ordered (2^n) δ p z) θ b)
      (send o (PriceTransport.Mesh.rep e ρ (score z' (center δ p')) n θ)) := by
  intro a d ha hd he
  obtain ⟨i,hi⟩ := active hc hb ht ha
  obtain ⟨j,hj⟩ := active hc hb ht hd
  simp only [send,hi,hj,Option.bind_some,PriceTransport.Mesh.rep]
  apply PriceTransport.Mesh.owner_eq
  funext k
  rw [live_sig ha, live_sig hd] at he
  have hh := congrFun he k
  rw [signature_eq hs hl hu,signature_eq hs hl hu, Nat.add_right_cancel_iff,
    hc.fields _ _ hi, hc.fields _ _ hj] at hh
  exact hh

abbrev Occupied (p : ι → ℕ) := ↥(univ.image p)

def site (p : ι → ℕ) : Occupied p → ℕ := Subtype.val

omit [DecidableEq ι] in
theorem unique (p : ι → ℕ) : Function.Injective (site p) :=
  fun _ _ h => Subtype.ext h

omit [DecidableEq ι] in
theorem every (p : ι → ℕ) (i : ι) : ∃ j, site p j = p i :=
  ⟨⟨p i, mem_image_of_mem _ (mem_univ _)⟩, rfl⟩

omit [DecidableEq ι] in
theorem occupied (p : ι → ℕ) (j : Occupied p) : ∃ i, p i = site p j := by
  obtain ⟨i,_,hi⟩ := mem_image.mp j.property
  exact ⟨i,hi⟩

include hc in
omit [DecidableEq α] [DecidableEq ι] [Fintype α] [Fintype Z] in
theorem interior (j : Occupied p') : 0 < site p' j ∧ site p' j < T := by
  obtain ⟨i,hi⟩ := occupied p' j
  rw [← hi]
  exact hc.live i

include hc in
omit [Fintype β] [DecidableEq ι] in
theorem ready {e : α ↪ γ} {proj : Finset α → Finset β} {h : History β}
    (hp : batch (ordered (2^n) δ p z) θ e g proj ⊆ h.toFinset) (j : Occupied p') :
    requests e g (live (ordered (2^n) δ p z) θ (site p' j)) proj ⊆ h.toFinset := by
  obtain ⟨i,hi⟩ := occupied p' j
  obtain ⟨a,ha⟩ := hc.onto i
  have he : (ordered (2^n) δ p z).pos a = p' i := hc.pos _ _ ha
  rw [← hi, ← he]
  exact (contains _ _ _ _ _ _).trans hp

end
end SFM.Repair.Tie
