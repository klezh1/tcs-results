module

public import SFM.MeasuredSampleCompiler

/-!
# Catalogue of all measured outputs of a finite policy

Stopping with a measured affine expression need not imply that a sign of
that expression has already been requested. To use it in later arithmetic,
fix one policy on the small menu and list all its possible output forms.
This recursion includes unreachable replies and zero-probability signals.
-/

@[expose] public section
namespace SFM.FiniteMenu

open Finset Kernels MeasuredSample
open scoped Classical
noncomputable section

variable {Q R P Y : Type} {S : List Q → Type} {h : List Q} {d b : ℕ}
  {ok : List Q → Y → Prop} [Fintype R]

def leafForms (value : Y → Form P) :
    {h : List Q} → {d b : ℕ} → Policy Q R Y S h d b → Finset (Form P)
  | _, _, _, .output y => {value y}
  | _, _, _, .query _ k => univ.biUnion (fun r => leafForms value (k r))
  | _, _, _, .signal _ k => univ.biUnion (fun u => leafForms value (k u))

def replyForms (value : Y → Form P) (s : R → Policy Q R Y S h d b) :=
  univ.biUnion fun r => leafForms value (s r)

theorem leafForms_subset (value : Y → Form P) (p : Policy Q R Y S h d b)
    {F : Finset (Form P)} (hf : leafForms value p ⊆ F) :
    Safe (fun _ y => value y ∈ F) p := by
  induction p with
  | output y => exact hf (mem_singleton_self _)
  | query a k ih =>
    rw [Safe]
    exact fun r => ih r (fun _ ha => hf (mem_biUnion.mpr ⟨r,mem_univ _,ha⟩))
  | signal a k ih =>
    rw [Safe]
    exact fun u => ih u (fun _ ha => hf (mem_biUnion.mpr ⟨u,mem_univ _,ha⟩))

theorem leafForms_safe (value : Y → Form P) (p : Policy Q R Y S h d b) :
    Safe (fun _ y => value y ∈ leafForms value p) p :=
  leafForms_subset value p (Subset.refl _)

theorem replyForms_safe (value : Y → Form P) (s : R → Policy Q R Y S h d b) (v : R) :
    Safe (fun _ y => value y ∈ replyForms value s) (s v) :=
  leafForms_subset value _ (fun _ ha => mem_biUnion.mpr ⟨v,mem_univ _,ha⟩)

omit [Fintype R] in
theorem safe_conjoin {post : List Q → Y → Prop} {p : Policy Q R Y S h d b}
    (h₁ : Safe ok p) (h₂ : Safe post p) :
    Safe (fun l y => ok l y ∧ post l y) p := by
  induction p with
  | output y => exact ⟨h₁,h₂⟩
  | query _ _ ih =>
    rw [Safe]
    exact fun r => ih r (h₁ r) (h₂ r)
  | signal _ _ ih =>
    rw [Safe]
    exact fun u => ih u (h₁ u) (h₂ u)

omit [Fintype R] in
theorem safe_implies {post : List Q → Y → Prop} {p : Policy Q R Y S h d b}
    (hs : Safe ok p) (ht : ∀ l y, ok l y → post l y) : Safe post p := by
  induction p with
  | output y => exact ht _ y hs
  | query _ _ ih =>
    rw [Safe]
    exact fun r => ih r (hs r)
  | signal _ _ ih =>
    rw [Safe]
    exact fun u => ih u (hs u)

theorem leafForms_attach (value : Y → Form P) (p : Policy Q R Y S h d b) (hs : Safe ok p) :
    Safe (fun l y => ok l y ∧ value y ∈ leafForms value p) p :=
  safe_conjoin hs (leafForms_safe _ _)

theorem replyForms_attach (value : Y → Form P) (s : R → Policy Q R Y S h d b) (v : R)
    (hs : Safe ok (s v)) : Safe (fun l y => ok l y ∧ value y ∈ replyForms value s) (s v) :=
  safe_conjoin hs (replyForms_safe _ _ _)

end
end SFM.FiniteMenu
