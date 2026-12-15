module

public import SFM.RestrictionAuditSetupConfig

/-!
# Selecting a paid calibration description

Keep the phase while bounding the one-trial tail. It can be forgotten
when deciding which result to retain, since the description already
specifies the exact charge and the correctness predicate.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Setup
open Finset MeasuredSample PriceTransport SlabSlack
open scoped Classical
noncomputable section

variable {α J : Type} [Fintype α] [DecidableEq α] (μ : SlabSlack.Law J)
    {h : History α} {q b : ℕ} {δ : ℝ} {S : J → Finset (Stamp α)}
    (hv : ∀ j ∈ μ.support, Valid h q b δ (S j) (sampler h.toFinset q b δ (S j)))

def available (S : J → Finset (Stamp α)) := μ.support.biUnion S

def winner (v : Goal α (Stamp α)) (r : ℕ) := Repeat.best v Stamp.cost r

include hv

theorem combined_timed :
    Timed h q (b + μ.support.card) (Ticket (accept (available μ S)))
      (combined μ h.toFinset q b δ S) := by
  apply Choice.timed_rounded μ (v := fun j => sampler h.toFinset q b δ (S j))
  intro j hj
  exact Ticket.map (F := accept (available μ S)) (hv j hj).1 id
    (fun _ _ _ hz => ⟨mem_biUnion.mpr ⟨j,hj,hz.1⟩,hz.2⟩)

theorem winner_timed (hc : ∀ j ∈ μ.support, ∀ l s, accept (S j) l s → Measured l s.cost)
    (r : ℕ) :
    Timed h ((r+1)*q) ((r+1)*(b+μ.support.card)) (Ticket (accept (available μ S)))
      (winner (combined μ h.toFinset q b δ S) r) := by
  refine Repeat.timed Stamp.cost (combined_timed μ hv) ?_ r
  intro l s hs
  obtain ⟨j,hj,hsj⟩ := mem_biUnion.mp hs.1
  exact hc j hj l s ⟨hsj,hs.2⟩

variable {f : Table α} (hf : IsSubmodular f)
include hf

theorem winner_accuracy (r : ℕ) :
    winner (combined μ h.toFinset q b δ S) r f (miss (hit f)) ≤ ((r:ℝ)+1) * δ := by
  have hu : combined μ h.toFinset q b δ S f (miss (hit f)) ≤ δ :=
    ((Choice.rounded μ).mono (g := fun _ => δ)
      (f := fun j => sampler h.toFinset q b δ (S j) f (miss (hit f)))
      (fun j hj => (hv j hj).2 f hf)).trans_eq ((Choice.rounded μ).mean_const _)
  exact (Repeat.union_best Stamp.cost (Ticket.expectation (combined_timed μ hv) hf)
    r (miss_nonneg _)).trans (mul_le_mul_of_nonneg_left hu (by positivity))

theorem winner_tail (r : ℕ) {a : J → ℝ} {x : ℝ}
    (hn : ∀ j ∈ μ.support, 0 ≤ a j) (hx : (Choice.rounded μ).mean a ≤ x)
    (ha : ∀ j ∈ μ.support, ∀ l s, accept (S j) l s → hit f s → s.cost f ≤ a j)
    (hs : δ ≤ 1/4) :
    winner (combined μ h.toFinset q b δ S) r f
      (Selection.bad Stamp.cost f (4*x)) ≤ (1/2)^(r+1) := by
  refine Repeat.tail Stamp.cost (Ticket.expectation (combined_timed μ hv) hf) r ?_
  exact Trial.cheap (Y := fun _ => Stamp α) μ (fun _ => hit) (fun _ => Stamp.cost)
    (E := fun j => accept (S j)) (v := fun j => sampler h.toFinset q b δ (S j))
    (fun j hj => (hv j hj).1) hf (fun j hj => (hv j hj).2 f hf) hn hx ha hs

end
end SFM.RestrictionAudit.Setup
