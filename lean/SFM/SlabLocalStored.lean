module

public import SFM.SlabLocalSetup

/-!
# The stored information needed after a birth

Only one paid address and one affine form per birth slab need persist.
At later histories the old address is compared to the new incumbent.
The stored forms can be evaluated on the current retained support
without knowing which input is the true table.
-/

@[expose] public section
namespace SFM.SlabLocal
open Finset Slab Kernels Resample FiniteMenu FilterTail
open scoped Classical
noncomputable section

structure Stored (n : ℕ) (σ : Type) where
  witness : Finset (Fin n)
  width : σ → Form (Finset (Fin n))

variable {n : ℕ} {α ι σ Ω : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [Fintype Ω] [DecidableEq α] [DecidableEq ι]
  {ρ : RestrictionAudit.Labels (Fin n) α} {D : Layout α ι σ}
  {s : Budget.Scale} {L : Limits s n σ}
  {hm : ∀ z, (D.region z).card ≤ slabSize s} {M : Global n}
  {μ : Law Ω} {f : Ω → Finset (Fin n) → ℝ}

namespace Stored
variable (R : Stored n σ)

def valuesAt (g : Finset (Fin n) → ℝ) (z : σ) := (R.width z).eval g

structure Known (M : Global n) (ρ : RestrictionAudit.Labels (Fin n) α) (D : Layout α ι σ)
    (l : List (Finset (Fin n))) : Prop where
  empty : (∅ : Finset (Fin n)) ∈ l
  full : (univ : Finset (Fin n)) ∈ l
  sampled : R.witness ∈ l
  measured : ∀ z, R.width z ∈ M.measured
  paid : ∀ z, (R.width z).Supported l
  endpoints : ∀ z, RestrictionAudit.expand ρ (D.start z) ∈ l ∧
    RestrictionAudit.expand ρ (D.start z ∪ D.region z) ∈ l

variable {R}

omit [Fintype σ] in
theorem Known.longer {h l : List (Finset (Fin n))} (H : R.Known M ρ D h) (hl : h ⊆ l) :
    R.Known M ρ D l :=
  ⟨hl H.empty,hl H.full,hl H.sampled,H.measured,fun z => support_mono (H.paid z) (fun _ h => hl h),
    fun z => ⟨hl (H.endpoints z).1,hl (H.endpoints z).2⟩⟩

variable (R) in
structure Good (ρ : RestrictionAudit.Labels (Fin n) α) (D : Layout α ι σ) (s : Budget.Scale)
    (hm : ∀ z, (D.region z).card ≤ slabSize s) (g : Finset (Fin n) → ℝ) : Prop where
  calibrated : Valid ρ D g (R.valuesAt g)
  tail : (below (values (RestrictionAudit.birthLabels ρ D hm) g) (g R.witness)).card ≤ tailCap s

theorem Good.decrease {g : Finset (Fin n) → ℝ} (H : R.Good ρ D s hm g)
    {U : Finset (Fin n)} (hu : g U ≤ g R.witness) :
    (below (values (RestrictionAudit.birthLabels ρ D hm) g) (g U)).card ≤ tailCap s := by
  refine le_trans (card_le_card ?_) H.tail
  exact fun i hi => mem_filter.mpr ⟨mem_univ i,(mem_filter.mp hi).2.trans_le hu⟩

end Stored

namespace Setup
variable (A : Setup ρ D L hm M μ f)

def store (U : Finset (Fin n)) (v : Menu.Signs M.I) : Stored n σ :=
  ⟨U,widths ρ D A.tapes M L.two v⟩

theorem store_known (h : List (Finset (Fin n))) (a : Ω) (v : Menu.Signs M.I) :
    let z := SignOracle.finish (observe M.target) (f a) h A.plan
    (A.store z.2 v).Known M ρ D z.1 := by
  obtain ⟨hp,hu⟩ := A.known h a
  exact ⟨hp.empty,hp.full,hu,widths_in ρ D A.tapes M L.two v,
    widths_paid ρ D A.tapes M L.two v hp,hp.boundaries⟩

theorem store_good (h : List (Finset (Fin n))) (a : Ω) (v : Menu.Signs M.I)
    (U : Finset (Fin n)) (hp : ¬ bad ρ D L hm M f A.tapes a h v U) :
    (A.store U v).Good ρ D s hm (f a) := by
  rw [bad,not_or,not_not] at hp
  exact ⟨hp.1,le_of_not_gt hp.2⟩

end Setup
end
end SFM.SlabLocal
