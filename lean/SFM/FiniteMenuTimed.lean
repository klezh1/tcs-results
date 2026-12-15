module

public import SFM.FiniteMenuStockSize
public import SFM.FiniteMenuPilotBits
public import SFM.MeasuredSampleTimedCalibration

/-!
# Timed absolute pilots for the entire prior-independent menu

There is one fixed parameter recipe. Only the reference permutation,
projection and past address list are supplied at a call. All returned
calibrations have already been included in the measurement stock.
-/

@[expose] public section
namespace SFM.FiniteMenu
open Finset Kernels MeasuredSample SampleGrid Bucket Simulation Catalogue Parameters
open scoped Classical
noncomputable section

namespace TimedForms

variable {n m : ℕ} {δ : Type} [LinearOrder δ]

def tests (n m : ℕ) := Pilot.timedStock (Fin m) (layers n) 16 (repeats n) (bands n)

def bits (n m : ℕ) := pilotBits (Fintype.card (Fin m)) (layers n) 16 (repeats n) (bands n)

def chosen (r : Pilot.Order (Fin m)) (hn : 0 < n) (hm : m ≤ n) :
    Strategy (tests n m) (report (Fin m) (Mark (Fin m))) [] (calls n) (bits n m) :=
  (Pilot.timed_available r (L := layers n)
    (by rw [Fintype.card_fin]; exact hm.trans (Parameters.cover hn).le)
      (R := 16) (k := repeats n) (J := bands n) (Subset.refl _) []).choose

theorem law (s : Fin m ↪ δ) (hn : 0 < n) (hm : m ≤ n) :
    Pilot.Law (chosen (Pilot.order s) hn hm) s (layers n) 16 (repeats n) (bands n) := by
  unfold Pilot.Law
  rw [← Pilot.pilot_order s]
  exact (Pilot.timed_available (Pilot.order s) (L := layers n)
    (by rw [Fintype.card_fin]; exact hm.trans (Parameters.cover hn).le)
      (R := 16) (k := repeats n) (J := bands n) (Subset.refl _) []).choose_spec

def outputs (n m : ℕ) : Forms m :=
  if h : 0 < n ∧ m ≤ n then univ.biUnion fun r : Pilot.Order (Fin m) =>
    replyForms (PilotForms.scalar (Fin m)) (chosen r h.1 h.2)
  else ∅

theorem emitted (r : Pilot.Order (Fin m)) (hn : 0 < n) (hm : m ≤ n) :
    replyForms (PilotForms.scalar (Fin m)) (chosen r hn hm) ⊆ outputs n m := by
  rw [outputs,dite_eq_left (And.intro hn hm)]
  exact fun _ ha => mem_biUnion.mpr ⟨r,mem_univ _,ha⟩

theorem duration (hn : 32 ≤ n) (hm : m ≤ n) : calls n + bits n m + 3 ≤ n^11 := by
  rw [bits,Fintype.card_fin]
  exact pilot_length hn hm

end TimedForms

namespace Global
open TimedForms

variable {n m : ℕ} {δ : Type} [LinearOrder δ] (P : Global n)
    {h : List (Addr n)}

def timed : Global n :=
  { P.stock with minors := fun k =>
      P.stock.minors k ∪ (tests n k.val ∪ outputs n k.val) }

theorem sized_timed : P.timed.Sized := ⟨P.sized_stock.extent,P.sized_stock.values⟩

theorem timed_prior (k : Fin (n+1)) : P.stock.minors k ⊆ P.timed.minors k :=
  subset_union_left

theorem timed_stock (hm : m ≤ n) :
    projections (Addr n) (tests n m ∪ outputs n m) ⊆ P.timed.measured := by
  let k : Fin (n+1) := ⟨m,Nat.lt_succ_of_le hm⟩
  have he : tests n m ∪ outputs n m ⊆ P.timed.minors k := subset_union_right
  exact (projections_mono he).trans
    ((gather_subset P.timed.minors k).trans P.timed.minors_in)

abbrev Run (P : Global n) (m : ℕ) (h : List (Addr n)) :=
  Menu.Signs P.I → Tree P.observation (PilotAnswer n m) h (calls n) (bits n m)

def Retained (t : P.Run m h) : Prop :=
  ∀ v, Safe (fun l c => c.1.Supported l ∧ c.1 ∈ P.measured) (t v)

def Decoded (s : Fin m ↪ δ) (t : P.Run m h) (x : Addr n → ℝ) (f : Addr m → ℝ) : Prop :=
  (∀ g, payoff P.observation x (g ∘ atTable x)
      (t (observe P.target x h)) =
        Program.mean f g (Bucket.pilot s (layers n) 16 (repeats n) (bands n))) ∧
  ∀ T, Bucket.Every f T (Bucket.pilot s (layers n) 16 (repeats n) (bands n)) →
    EveryLeaf P.observation x (T ∘ atTable x) (t (observe P.target x h))

theorem timed_projection (hn : 0 < n) (hm : m ≤ n) (s : Fin m ↪ δ)
    (φ : Addr m → Addr n) (o : Option (Addr n)) (ho : (offset o).Supported h) :
    ∃ t : P.timed.Run m h, P.timed.Retained t ∧
      ∀ x, IsSubmodular (localTable φ o x) → P.timed.Decoded s t x (localTable φ o x) := by
  have hsub : projections (Addr n) (tests n m) ⊆ P.timed.target :=
    (projections_mono subset_union_left).trans ((P.timed_stock hm).trans P.timed.measured_in)
  have e := projected_of_forms hsub φ o
  obtain ⟨t,ht,hpay⟩ := realize_with_output e (l := []) (by simp) ho
    (chosen (Pilot.order s) hn hm) (law s hn hm)
  refine ⟨t,fun v => ?_,hpay⟩
  have hout := (emitted (Pilot.order s) hn hm).trans (subset_union_right (s₁ := tests n m))
  exact safe_implies (ht v) (fun _ _ hc =>
    ⟨hc.1, P.timed_stock hm (projections_mono hout hc.2)⟩)

theorem timed_minor (hn : 0 < n) (hm : m ≤ n) (s : Fin m ↪ δ)
    (ρ : RestrictionAudit.Labels (Fin n) (Fin m)) (ho : RestrictionAudit.expand ρ ∅ ∈ h) :
    ∃ t : P.timed.Run m h, P.timed.Retained t ∧
      ∀ x, IsSubmodular x → P.timed.Decoded s t x (RestrictionAudit.table ρ x) := by
  obtain ⟨t,ht,hpay⟩ := P.timed_projection hn hm s
    (RestrictionAudit.expand ρ) (some (RestrictionAudit.expand ρ ∅)) (offset_paid ho)
  refine ⟨t,ht,fun x hx => ?_⟩
  specialize hpay x
  rw [Local.table_eq] at hpay
  exact hpay (RestrictionAudit.submodular ρ hx)

end Global
end
end SFM.FiniteMenu
