module

public import SFM.RestrictionAuditSetupPhase

/-!
# A finite public setup family with the two required tail bounds

Every admissible phase can be replaced by the same finite-choice
construction. No phase-dependent success threshold is used to choose
that construction. The subsequent cost estimate may use any upper
envelope for the actual trial costs on correct records.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Setup
open Finset MeasuredSample PriceTransport SlabSlack
open scoped Classical
noncomputable section

variable {α J : Type} {Y : J → Type} [Fintype α] [DecidableEq α]
    {μ : SlabSlack.Law J} {E : ∀ j, History α → Y j → Prop}
    {P : ∀ j, Table α → Y j → Prop} {c : ∀ j, Y j → Table α → ℝ} {C : Finset (Stamp α)}
    {q b M r : ℕ} {δ : ℝ} {h : History α}

def experiments (C : Finset (Stamp α)) (M q b r : ℕ) (δ : ℝ) :=
  (pool C M q b δ).image fun v => winner v r

def select (μ : SlabSlack.Law J) (E : ∀ j, History α → Y j → Prop)
    (P : ∀ j, Table α → Y j → Prop) (c : ∀ j, Y j → Table α → ℝ)
    (C : Finset (Stamp α)) (h : History α) (q b r : ℕ) (δ : ℝ) :=
  winner (combined μ h.toFinset q b δ (menus E P c C)) r

theorem select_mem (hm : μ.support.card ≤ M) :
    select μ E P c C h q b r δ ∈ experiments C M q b r δ :=
  mem_image.mpr ⟨_,combined_mem μ h.toFinset q b δ (S := menus E P c C)
    (fun j _ => menus_sub E P c C j) hm,rfl⟩

structure Task (μ : SlabSlack.Law J) (E : ∀ j, History α → Y j → Prop)
    (P : ∀ j, Table α → Y j → Prop) (c : ∀ j, Y j → Table α → ℝ)
    (C : Finset (Stamp α)) (h : History α) (q b : ℕ) (δ : ℝ) : Prop where
  calibration : ∀ j ∈ μ.support, ∃ v, Timed h q b (Ticket (E j)) v ∧
    ∀ f, IsSubmodular f → v f (miss (P j f)) ≤ δ
  measured : ∀ j ∈ μ.support, ∀ l y, E j l y → Measured l (c j y)
  finite : ∀ j ∈ μ.support, ∀ l y, E j l y → encode (E j) (P j) (c j) y ∈ C

namespace Task
variable (A : Task μ E P c C h q b δ)
include A

theorem valid (j : J) (hj : j ∈ μ.support) :
    Valid h q b δ (menus E P c C j) (sampler h.toFinset q b δ (menus E P c C j)) := by
  obtain ⟨v,ht,ha⟩ := A.calibration j hj
  exact representative ht ha (A.finite j hj)

theorem timed (r : ℕ) :
    Timed h ((r+1)*q) ((r+1)*(b+μ.support.card))
      (Ticket (accept (available μ (menus E P c C)))) (select μ E P c C h q b r δ) := by
  apply winner_timed μ A.valid
  intro j hj l s hs
  obtain ⟨y,hy,he,_⟩ := witness _ _ _ _ hs
  rw [← he]
  exact A.measured j hj _ _ hy

variable {f : Table α} (hf : IsSubmodular f)
include hf

theorem accuracy (r : ℕ) :
    select μ E P c C h q b r δ f (miss (hit f)) ≤ ((r:ℝ)+1) * δ :=
  winner_accuracy μ A.valid hf r

theorem guarantee (r : ℕ) {a : J → ℝ} {x : ℝ}
    (hn : ∀ j ∈ μ.support, 0 ≤ a j) (hx : (Choice.rounded μ).mean a ≤ x)
    (ha : ∀ j ∈ μ.support, ∀ l y, E j l y → P j f y → c j y f ≤ a j)
    (hs : δ ≤ 1/4) :
    select μ E P c C h q b r δ f (Selection.bad Stamp.cost f (4*x)) ≤ (1/2)^(r+1) := by
  refine winner_tail μ A.valid hf r hn hx ?_ hs
  intro j hj l s hu hz
  obtain ⟨y,hy,he,hp⟩ := witness _ _ _ _ hu
  rw [← he]
  exact ha j hj l y hy ((hp f).mpr hz)

end Task
end
end SFM.RestrictionAudit.Setup
