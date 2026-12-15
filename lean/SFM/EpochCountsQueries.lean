module

public import SFM.EpochCountsReadGrid
public import SFM.InternalPriceInvoiceEmpty
public import SFM.SparseSelected

/-!
# Deterministic reads for one sparse row

Both parts of the physical pilot need the same phase. The additional
addresses read the dyadic sort bill and the four corners of the selected
shores. An empty row needs no additional address.
-/

@[expose] public section
namespace SFM.FiniteMenu.Schedule.Fits
open BaseField

theorem portion {n : ℕ} {α ι : Type} {G : Global n}
    {J K : List (Instruction α ι)} (h : Fits K G) (hs : J.Sublist K) :
    Fits J G :=
  ⟨h.input,h.sized,h.capacity,hs.length_le.trans h.length,
    ((hs.map _).sum_le_sum (fun _ _ => Nat.zero_le _)).trans h.charge,
    fun I hi => h.steps I (hs.subset hi),fun I hi => h.heights I (hs.subset hi)⟩

end SFM.FiniteMenu.Schedule.Fits

namespace SFM.Sparse.Board.Job
open Finset BaseField FiniteMenu FiniteMenu.Catalogue InformationCost Repair
open scoped Classical
noncomputable section

variable {ι Y Z V : Type} [Fintype ι] [Fintype Y] [Fintype Z] [DecidableEq V]
    {s : Budget.Scale} {n e : ℕ} {u r C : ℝ} {D : ι → ι → ℝ} {q : ι → ℝ}
    {A : ι → Finset V} {pre : Finset V} {L : List ι}
    (J : Job Y Z s n r u C D q A pre L) (proj : Finset V → Addr n)
    (G : Global n)

def bill := if J.S.positions L = 0 then 0
  else 2*(J.S.positions L * (J.S.keys.length+1)) + 4

def Receipts (reads : List (Addr n)) :=
  reads.length ≤ J.bill ∧
    ∀ (paid : List (Addr n)), reads ⊆ paid →
      ∀ t : Instruction V ι → ℝ, (∀ I ∈ J.T.acts, I.physical A proj (t I) ⊆ paid) →
        Nonempty (J.T.Measured pre proj G paid t)

theorem receipt (hp : Large s n) (hd : Dyadic.Good s e)
    (hq : ∀ i, (0 ≤ q i ∧ q i ≤ 1) ∧ aligned 0 (Dyadic.unit e) (q i))
    {k : ℕ} (he : r = 4*(k:ℝ) * Dyadic.unit e) (hr : r ≤ 8)
    (hm : J.S.positions L * (J.S.keys.length+1) ≤ G.bound)
    (hs : Schedule.Fits J.T.acts G) :
    ∃ reads, J.Receipts proj G reads := by
  have hv := Runs.dyadic_small e (fun i => J.S.q (J.S.label i)) L
    (fun i hi => by rw [J.center i hi]; exact hq i)
  have ht := (hp.dyadic hd).trans (hs.sized.finite_power (by decide) hs.input)
  have hf : Listed G.numbers (2 * J.S.h) := by
    rw [J.height]
    exact hs.sized.period hp hd he hr
  obtain ⟨l,hl,h⟩ := J.T.read_count pre proj J.ordered hv hm ht ht hf hs (List.Sublist.refl _)
  refine ⟨l,hl,?_⟩
  intro paid hl t ha
  apply h paid hl t
  rw [J.atoms]
  exact ha

end
end SFM.Sparse.Board.Job
