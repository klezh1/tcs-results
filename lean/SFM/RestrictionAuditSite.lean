module

public import SFM.RestrictionAuditResponse

/-!
# Instantiating the measured visit on the surviving input rows

The launch uses the positive retained law, expanded paid addresses and
the physical oracle. The hypotheses on measured slab widths remain
separate. No additional sign agreement, local minimizer or projection
oracle is assumed.
-/

@[expose] public section
namespace SFM

open Finset Slab Prior Kernels FiniteMenu RestrictionAudit LiveProgress
open scoped Classical
noncomputable section

namespace RestrictionAudit.Epoch

variable {n : ℕ} {ι σ Ω τ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [Fintype Ω]
  {g : Ground n} (E : Epoch g Ω) {s : Budget.Scale}
  (K : Finset (Form (Finset (Fin n))))
  (v : Ω → {f : Finset (Fin n) → ℝ // IsSubmodular f})
  (u : State Ω (Finset (Fin n)) τ) (hu : u.positive)
  (D : Layout (Fin E.restriction.size) ι σ)

theorem reached (ha : E.admitted (u.rows hu) s)
    (h : Uniform ((menu K).exactProblem IsSubmodular) v u)
    (hd : differences (Finset (Fin n)) ⊆ K)
    (hg : g.Valid u.weight (fun a => designated (v a).val))
    (he : E.Valid (fun a => designated (v a).val) u.weight)
    (hp : ∀ U ∈ complete D E.restriction.labels, U ∈ u.paid)
    (L : Ω → σ → ℝ)
    (hw : ∀ a, 0 < u.weight a → E.keep a → ∀ z S T, Cut D.A (D.atoms z) S T →
      Interleave.mass (v a).val (expand E.restriction.labels (D.start z))
        (active E.restriction.labels S) (active E.restriction.labels T) ≤ L a z) :
    Nonempty (Site.Reached (supported (u.rows hu) E.keep (E.retained_pos _ s ha))
      (fun a => (v a).val) K u.paid E.restriction D) := by
  obtain ⟨r⟩ := ready_reply K v u hu h E.keep (E.retained_pos _ s ha)
  refine ⟨⟨r, hd, fun a _ => (v a).property, ?_, fun _ h => hp _ (needed_subset _ _ h), L, ?_⟩⟩
  · intro a h
    obtain ⟨hk,hp⟩ := (mem_supported _ _ _ a).mp h
    exact he.retains _ _ hg _ ((u.support hu a).mp hp) hk
  · intro a h
    obtain ⟨hk,hp⟩ := (mem_supported _ _ _ a).mp h
    exact hw _ ((u.support hu a).mp hp) hk

end RestrictionAudit.Epoch

namespace LiveProgress.Site.Measurements

variable {γ α ι σ : Type} {β Ω : Type*}
  [Fintype γ] [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq γ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {ν : SlabSlack.Law Ω} {f : Ω → Finset γ → ℝ}
  {K : Finset (Form (Finset γ))} {l : List (Finset γ)} {ρ : Labels γ α}
  {D : Layout α ι σ} {r : α ↪ β} {t : Slab.Scale ι}
  {H : Site ν f K l ρ D} (R : H.Measurements r t)

theorem table (o : Ω) (ho : o ∈ ν.support) :
    (R.frame.V o).f = localTable (expand ρ) (some (expand ρ ∅)) (f o) := by
  change (H.visit r o).f = _
  rw [H.visit_at r o ho, Local.table_eq]
  rfl

theorem signs (o : Ω) (ho : o ∈ ν.support) : observe K (f o) l = H.reply.signs :=
  (H.reply.same _ ho).symm

end LiveProgress.Site.Measurements

namespace RestrictionAudit.Epoch

variable {n : ℕ} {ι σ Ω β : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [LinearOrder β]
    {g : Ground n} (E : Epoch g Ω) {ν : SlabSlack.Law Ω}
    {K : Finset (Form (Finset (Fin n)))} {l : List (Finset (Fin n))}
    {f : Ω → Finset (Fin n) → ℝ}
    {D : Layout (Fin E.restriction.size) ι σ}
    {r : Fin E.restriction.size ↪ β} {t : Slab.Scale ι}
    (H : Site.Reached ν f K l E.restriction D) (R : H.site.Measurements r t)

theorem launch_bit (i : Fin E.live.size) (o : Ω) (ho : o ∈ ν.support) :
    Posterior.bit (R.frame.V o).X i =
      Movement.flag (fun a => bits (fun b => designated (f b)) (E.address i) a = true) o := by
  change Posterior.bit (H.site.visit r o).X i = _
  rw [H.site.visit_at r o ho, E.address_eq i]
  change Posterior.bit (H.site.X o) i = _
  refine (H.bit_eq o i).trans ?_
  change Posterior.bit (designated (f o)) (E.restriction.rep i) =
    Movement.flag (fun a => decide (E.restriction.rep i ∈ designated (f a)) = true) o
  simp [Posterior.bit, Movement.flag]

end RestrictionAudit.Epoch

end
end SFM
