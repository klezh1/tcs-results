module

public import SFM.InternalPricePilotSelector
public import SFM.InternalPricePilotExecution
public import SFM.InternalPriceSamplers

/-!
# The full second reading of a linear execution

The selector takes the common public ledgers and the forms supported
by their measured corners. The endpoint policy is called only after
the choice of the physical site. Its certificate matches the law of
the batch in every retained world.
-/

@[expose] public section
namespace SFM.BaseField.Execution
open Finset Slab SlabSlack InternalPrice InternalPrice.PilotRoute LiveProgress
  FiniteMenu FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {α ι σ β Ω W : Type}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {q : Scale ι}
  [Fintype W] [DecidableEq W] {A : Frame D r q Ω} {s : Budget.Scale}

theorem Shared.table_reading {E : Execution A s W} {z o : Ω} (h : E.Shared z o)
    (ha : ∀ i j, i ≠ j → Disjoint (D.A i) (D.A j))
    (f : Finset α → ℝ) (hf : IsSubmodular f) (he : (A.V o).f = f)
    (g : Option (Key α ι) → ℝ) :
    ∑ j, ((E.setup z).odds D.A f ha hf).prob j * (E.setup z).reward D.A f g j =
      ∑ i, (E.plan.batches o).weights.prob i * g i := by
  subst f
  exact h.reading ha g

section Minor
variable {m n k : ℕ} {D : Layout (Fin m) ι σ} {r : Fin m ↪ β}
  {A : Frame D r q Ω} {G : Global n} {paid : List (Addr n)}
  (E : Execution A s W) (z : Ω)
  (ρ : RestrictionAudit.Labels (Fin n) (Fin m))
  (x : Ω → Input n)
  (R : (E.setup z).Record D.A (RestrictionAudit.expand ρ) G paid)

include R in
theorem reader {u : ℤ} (hb : E.plan.Payment u) (hpos : A.Positive)
    (hs : ∀ o ∈ A.ν.support, E.Shared z o)
    (hx : ∀ o ∈ A.ν.support, (A.V o).f = RestrictionAudit.table ρ (x o).val)
    (hm : m ≤ n) (ho : RestrictionAudit.expand ρ ∅ ∈ paid)
    (hk : 1 ≤ k) (hsize : ∀ i, (D.A i).card ≤ k) :
    Nonempty (Reader G x paid
      (exchange ((E.plan.setting hb).family hpos) E.plan.batches)
      (1 + 144 * k ^ 4 + PilotRoute.calls ι)
      (Fintype.card (Fin m) + Fintype.card (Fin m) + (E.setup z).bits)) := by
  have ha := (Competitor.partition_of_perm D (.refl _)).separate
  obtain ⟨t,ht⟩ := R.selector ha hm ho
  refine exchange_reader ρ G (by rw [Fintype.card_fin]; exact hm)
    ((E.plan.setting hb).family hpos) x hx E.plan.batches
    (fun _ => R.bound) (fun _ => R.bound_mem) (fun _ => R.bound_paid) ?_
    (site D.A) hk (site_size D.A hsize) (fun _ _ => rfl) t ?_
  · intro o h j
    have he : R.bound.eval (x o).val =
        (E.setup z).scalar D.A (RestrictionAudit.table ρ (x o).val) :=
      R.bound_eval (x o).val ((x o).val (RestrictionAudit.expand ρ ∅))
    rw [← hx o h] at he
    exact he.trans (hs o h).scalar
  · intro o h g
    exact (ht (x o).val (x o).property g).trans
      ((hs o h).table_reading ha _ _ (hx o h) g)

end Minor
end
end SFM.BaseField.Execution
