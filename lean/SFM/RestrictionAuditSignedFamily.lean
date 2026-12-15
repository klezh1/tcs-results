module

public import SFM.RestrictionAuditTimedStock

/-!
# Uniform signed measurement bound for changing active sets

The physical table has size n. The local table and live quotient may
both shrink, and the active labels are a subtype of the subsets of
that quotient. Maximize over all three choices before the prior.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Signed.Stock
open Finset Kernels FiniteMenu MeasuredSample PriceTransport
open scoped Classical
noncomputable section

abbrev Family (n : ℕ) :=
  ∀ (_m s : ℕ) (U : Finset (Finset (Fin s))),
    Finset (PairDraw (Table (Fin n)) (Option ↥U))

variable {n m s : ℕ} (C : Family n) (Q B : ℕ)

def ceiling :=
  (range (n+1)).sup fun j =>
    (range (n+1)).sup fun k =>
      univ.sup fun U : Finset (Finset (Fin k)) => height (C j k U) Q B n

theorem height_le (hm : m ≤ n) (hs : s ≤ n) (U : Finset (Finset (Fin s))) :
    height (C m s U) Q B n ≤ ceiling C Q B := by
  unfold ceiling
  exact le_trans (le_sup (f := fun U => height (C m s U) Q B n) (mem_univ U))
    (le_trans (le_sup (f := fun k => univ.sup fun V => height (C m k V) Q B n)
      (mem_range.mpr (Nat.lt_succ_of_le hs)))
      (le_sup (f := fun j => (range (n+1)).sup fun k =>
        univ.sup fun V => height (C j k V) Q B n) (mem_range.mpr (Nat.lt_succ_of_le hm))))

theorem family_reader (P : Global n) {Ω : Type} {ν : SlabSlack.Law Ω}
    {U : Finset (Finset (Fin s))} {q b : ℕ}
    {d : PairDraw (Table (Fin n)) (Option ↥U)} {h : History (Fin n)}
    {x : Ω → {f : Finset (Fin n) → ℝ // IsSubmodular f}}
    (hc : Timed h q b (reader (Fin n) (Option ↥U)) d.payoff) (hd : d ∈ C m s U)
    (hm : m ≤ n) (hs : s ≤ n) (hq : q ≤ Q) (hb : b ≤ B)
    (ha : ceiling C Q B ≤ P.bound) (r : Menu.Signs P.I)
    (hr : ∀ i ∈ ν.support, observe P.target (x i).val h = r) :
    Nonempty (Reader ν x (fun i => (x i).val) h d P.aggregate P.target q b) := by
  have hp := global_reader (C m s U) Q B P (φ := id) (o := none) (x := x) (ν := ν)
    (paid := h) hc hd hq hb ((height_le C Q B hm hs U).trans ha)
    (fun _ h => h) offset_free r hr
    (fun i _ => by simpa only [local_none, Function.comp_id] using (x i).property)
  simpa only [local_none, Function.comp_id] using hp

end
end SFM.RestrictionAudit.Signed.Stock
