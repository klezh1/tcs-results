module

public import SFM.RepairTie

/-!
# Projecting tie corrections after the draw

The external assignment may change elsewhere in a bin. It suffices
that the assignment be constant within each signature of this tie.
None of these assignments enter the address list.
-/

@[expose] public section
namespace SFM.Repair.Tie

open Finset MeasuredSample Phases.Scores PriceTransport
open scoped Classical
noncomputable section

variable {α β γ Z δ ι : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [LinearOrder γ] [LinearOrder δ] [DecidableEq ι]
  {e : α ↪ γ} {g : α → α} {v : Snapshot α Z} {proj : Finset α → Finset β}
  {h : History β} {r : α → Option ι}

def Consistent (v : Snapshot α Z) (r : α → Option ι) : Prop :=
  ∀ i j, inside (v i) → inside (v j) → sig v i = sig v j → r i = r j

def output (v : Snapshot α Z) (r : α → Option ι) (i : α) : Option ι :=
  if inside (v i) then r i else none

omit [DecidableEq α] [DecidableEq ι] in
theorem projects (e : α ↪ γ) (hc : Consistent v r) (i : α) :
    (proxy e v i).bind r = output v r i := by
  cases hr : proxy e v i with
  | none =>
    have he : ¬ inside (v i) := by simp [proxy] at hr; simpa using hr
    simp [output, he]
  | some j =>
    obtain ⟨hi,he⟩ := proxy_mem e v hr
    have hj : inside (v j) := (mem_tag v he).trans hi
    exact (hc j i hj hi (congrArg Prod.snd he)).trans (ite_eq_left hi).symm

theorem projected_sum (e : α ↪ γ) (hc : Consistent v r) (w : α → ℝ) (a : ι) :
    (∑ j, if r j = some a then Travel.group (proxy e v) w j else 0) =
      ∑ i, if output v r i = some a then w i else 0 := by
  have he (j : α) : (if r j = some a then Travel.group (proxy e v) w j else 0) =
      ∑ i, if r j = some a then (if proxy e v i = some j then w i else 0) else 0 := by
    by_cases h : r j = some a <;> simp [h, Travel.group, Travel.pushed]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← projects e hc]
  cases he : proxy e v i with
  | none => simp
  | some j =>
    rw [sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp

variable (hp : requests e g v proj ⊆ h.toFinset)
    (hs : ∀ f, IsSubmodular f → IsSubmodular (f ∘ proj))
    (t : α ↪ δ)
include hp hs

omit [DecidableEq ι] in
theorem project_paid (r : α → Option ι) :
    Compiles h (8 * MeasuredSample.Mesh.depth α + 4) (discrete β (Bucket.Mark ι))
      (Marks.project r (sample e g v proj t)) :=
  Marks.project_paid _ _ (compiled hp hs t)

theorem project_exact {f : Table β} (hf : IsSubmodular f) (hc : Consistent v r) (a : ι) :
    let F := table g v proj f
    Marks.project r (sample e g v proj t) f (Bucket.value (2 * price e g v proj f) a) =
      ∑ i, if output v r i = some a then
        SignBase.greedyOn e F univ i - SignBase.greedyOn t F univ i else 0 := by
  dsimp only
  rw [Marks.project_moment _ _ (realized (compiled hp hs t) hf)]
  have he (i : α) :
      sample e g v proj t f (Bucket.value (2 * price e g v proj f) i) =
        Travel.group (proxy e v) (SignBase.greedyOn e (table g v proj f) univ) i -
        Travel.group (proxy e v) (SignBase.greedyOn t (table g v proj f) univ) i :=
    MeasuredSample.Mesh.corrected_exact _ _ _ (submodular _ _ _ (hs f hf)) i
  simp_rw [he]
  have hd (p : Prop) [Decidable p] (x y : ℝ) :
      (if p then x - y else 0) = (if p then x else 0) - (if p then y else 0) := by
    by_cases h : p <;> simp [h]
  simp only [hd, sum_sub_distrib]
  rw [projected_sum e hc, projected_sum e hc]

end
end SFM.Repair.Tie
