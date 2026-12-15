module

public import SFM.InternalPriceLength
public import SFM.InternalPricePilotReader
public import SFM.InternalPricePaid
public import SFM.InternalPriceCandidate

/-!
# Both physical price tests of a public execution

Only the list of measured instructions, the paid terms of the frame,
the common launch information and the geometric size limits are used
here. In particular no entropy gain, signal, site selector or tested
status of any experiment is an input.
-/

@[expose] public section
namespace SFM.BaseField.Execution
open Finset Slab SlabSlack InternalPrice InternalPrice.PilotRoute LiveProgress
  FiniteMenu FiniteMenu.Catalogue FilterTail Movement RelativeGain Prior
open scoped Classical
noncomputable section

variable {m n : ℕ} {ι σ β Ω W L U τ : Type} {Z : U → Type}
  [Fintype ι] [Fintype σ] [DecidableEq ι] [LinearOrder β]
  [Fintype Ω] [Fintype L] [Fintype U] [∀ j, Fintype (Z j)]
  [Fintype W] [DecidableEq W]
  {D : Layout (Fin m) ι σ} {r : Fin m ↪ β} {t : Scale ι}
  {A : Frame D r t Ω} {s : Budget.Scale} {G : Global n}
  (E : Execution A s W) (z : Ω)
  (ρ : RestrictionAudit.Labels (Fin n) (Fin m)) (x : Ω → Input n)
  (B : Type) [Fintype B] (u : State Ω (Addr n) τ) (hu : u.positive)
  {keep : Ω → Prop} {X : L → Ω → Bool} {label : Fin m → L} {D₀ : Records Ω U Z}

theorem candidates {a : ℤ} (hb : E.plan.Payment a) (hpos : A.Positive)
    (C : Source ((E.plan.setting hb).family hpos) s (u.rows hu) keep X label D₀ n)
    (Y : A.PaidTerms G (fun o => (x o).val) u.paid)
    (R : (E.setup z).Record D.A (RestrictionAudit.expand ρ) G u.paid)
    (hr : Reply A.ν (fun o => (x o).val) G.target u.paid)
    (hs : ∀ o ∈ A.ν.support, E.Shared z o)
    (hx : ∀ o ∈ A.ν.support, (A.V o).f = RestrictionAudit.table ρ (x o).val)
    (hm : m ≤ n) (ho : RestrictionAudit.expand ρ ∅ ∈ u.paid)
    (hsize : ∀ i, (D.region i).card ≤ slabSize s)
    (hd : (D.depth : ℝ) ≤ s.p 1) (hc : Fintype.card σ ≤ n)
    (ht : Fintype.card (E.setup z).Address ≤ n^48) :
    PhysicalTests.{0,0,0,0,0,0,0,0,0,0,0,0,0} s
      (Candidate.tests (G.observation.exactProblem IsSubmodular) x B s (n^50) u hu X D₀)
      ((E.plan.setting hb).family hpos) := by
  have hg : Fintype.card (Fin m) ≤ n := by rwa [Fintype.card_fin]
  have hi : Fintype.card ι ≤ n := by
    exact (Nat.cast_le.mp (Frame.Windows.ProbeLayout.card_atoms D)).trans hg
  have hi' : (Fintype.card ι : ℝ) ≤ s.n := by rw [C.size]; exact_mod_cast hi
  have hdepth := (Rates.depth_limit D s C.size hd).trans G.ground_le
  have hg' : 2 ≤ G.bound := (by decide : 2 ≤ 16).trans R.sized.R
  obtain ⟨v,hv,sv,ev⟩ := Y.theta_aggregate hg'
  choose b hmem hsup he using Y.allowance hdepth
  obtain ⟨P⟩ := reference_reader ρ G hg ((E.plan.setting hb).family hpos) x hx Y.count
    b hmem hsup (fun o h i => he i o h) hsize
  obtain ⟨Q⟩ := E.reader z ρ x R hb hpos hs hx hm ho (Rates.one s) (Rates.atoms D s hsize)
  exact Reader.candidates B (n^50) u hu P E.plan.batches Q C
    (by omega) (by omega) (Rates.reference_length s) (Rates.exchange_length s hi')
    (Rates.reference_tape s C.size hg hc) (Rates.exchange_tape s (E.setup z) C.size hi hm ht)
    (fun o h j hj => (hr.same o h).symm.trans (hr.same j hj)) v hv sv ev E.plan.route
    (fun o _ j _ => E.plan.telescope o j) (fun o _ => (E.plan.tariff o).balance)
    (fun o h j => ((E.plan.tariff o).scalar j).trans (E.plan.scalar hb o h))

end
end SFM.BaseField.Execution
