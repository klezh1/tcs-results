module

public import SFM.RestrictionAuditVisit
public import SFM.FiniteMenuLocal

/-!
# Selecting the incumbent from public observations

The paid addresses and their last reply suffice to choose one original
set. It is optimal among all paid sets simultaneously for every table
with that reply. This remains true after changing the current restriction.
-/

@[expose] public section
namespace SFM.RestrictionAudit

open Finset Kernels FiniteMenu Slab Interleave
open scoped Classical
noncomputable section

section Select
variable {Q : Type} [Fintype Q] {F : Finset (Form Q)} (hd : differences Q ⊆ F)
  (v : Menu.Signs ↥F)

def update (z p : Q) : Q := if better hd p z v then p else z

theorem update_spec {h : List Q} {x : Q → ℝ} (hv : v = observe F x h)
    {z p : Q} (hz : z ∈ h) (hp : p ∈ h) :
    update hd v z p ∈ h ∧ x (update hd v z p) = min (x z) (x p) := by
  rw [update, hv]
  have he := better_iff hd hp hz x
  split
  · next hlt => exact ⟨hp, (min_eq_right (he.mp hlt).le).symm⟩
  · next hge => exact ⟨hz, (min_eq_left (le_of_not_gt (mt he.mpr hge))).symm⟩

theorem scan_spec {h : List Q} {x : Q → ℝ} (hv : v = observe F x h)
    {z : Q} {l : List Q} (hz : z ∈ h) (hl : ∀ p ∈ l, p ∈ h) :
    let y := l.foldl (update hd v) z
    y ∈ h ∧ x y ≤ x z ∧ ∀ p ∈ l, x y ≤ x p := by
  induction l generalizing z with
  | nil => exact ⟨hz, le_rfl, by simp⟩
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    obtain ⟨hy, he⟩ := update_spec hd v hv hz hp
    obtain ⟨ht, hm, ha⟩ := ih hy (fun i hi => hl i (List.mem_cons_of_mem _ hi))
    rw [he] at hm
    refine ⟨ht, hm.trans (min_le_left _ _), ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hm.trans (min_le_right _ _)
    · exact ha i hi

/-- The list is newest first. Scan in chronological order, keeping
the previous incumbent when a query has equal value. -/
def choosePaid (fallback : Q) (h : List Q) : Q :=
  match h.reverse with
  | [] => fallback
  | z :: l => l.foldl (update hd v) z

theorem paid_spec (fallback : Q) {h : List Q} {x : Q → ℝ} (hv : v = observe F x h)
    (hh : h ≠ []) :
    choosePaid hd v fallback h ∈ h ∧ ∀ p ∈ h, x (choosePaid hd v fallback h) ≤ x p := by
  unfold choosePaid
  cases he : h.reverse with
  | nil => exact False.elim (hh (List.reverse_eq_nil_iff.mp he))
  | cons z l =>
    have hm (i : Q) : i ∈ h ↔ i ∈ z :: l := by rw [← he, List.mem_reverse]
    obtain ⟨hy, hz, ha⟩ := scan_spec hd v hv ((hm z).mpr List.mem_cons_self)
      (l := l) (fun i hi => (hm i).mpr (List.mem_cons_of_mem _ hi))
    refine ⟨hy, fun i hi => ?_⟩
    rcases List.mem_cons.mp ((hm i).mp hi) with rfl | hi
    · exact hz
    · exact ha i hi

end Select

variable {α β ι σ : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq β] [DecidableEq ι]
  {D : Layout β ι σ} {ρ : Labels α β} {F : Finset (Form (Finset α))}
  (hd : differences (Finset α) ⊆ F) (v : Menu.Signs ↥F)

/-- Every input at this reply can use the same incumbent. The minimizer
and certified upper estimates may depend on that input. -/
theorem readings_of_reply {h : List (Finset α)} {f : Finset α → ℝ}
    {X : Finset β} {L : σ → ℝ} (hv : v = observe F f h) (hf : IsSubmodular f)
    (hx : IsMinimizer f (expand ρ X))
    (hp : ∀ U ∈ needed D ρ, U ∈ h)
    (hw : ∀ s S T, Cut D.A (D.atoms s) S T →
      mass f (expand ρ (D.start s)) (active ρ S) (active ρ T) ≤ L s) :
    Readings D ρ f X (choosePaid hd v ∅ h) L h := by
  have hh : h ≠ [] := by
    have ht := hp _ (threshold_mem D ρ zero_lt_one le_rfl)
    intro he
    simp [he] at ht
  obtain ⟨hz, hb⟩ := paid_spec hd v ∅ hv hh
  exact ⟨hf, hx, hp, hz, hb, hw⟩

end
end SFM.RestrictionAudit
