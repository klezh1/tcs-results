module

public import SFM.FiniteMenuLedger

/-!
# Reopening a comparison receipt

A live decision first merges the calibrated anchors. It then replays
all the comparisons against one common choice of phase per anchor,
even if that anchor appeared in several different purchases.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh InformationCost
open Sparse.Parity FiniteMenu FiniteMenu.Catalogue InternalPrice RestrictionAudit
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (M : Global n) (f : Ω → Addr n → ℝ) (ρ : RestrictionAudit.Labels (Fin n) α)
  (paid : List (Addr n)) (rows : Finset Ω)
  (Y : R.Plans P) (S : Sparse.Subdivision s b)
  (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1) (hs : Fintype.card α ≤ n)

namespace Ledger
variable {R P M f ρ paid rows Y S hc hs} {m : List (Addr n)} {q : Finset Ω}
  (L : R.Ledger P M f ρ paid rows Y S hc hs)
  (X : Inspection (k := k) P M f ρ paid rows)

include L in
theorem restrict (hp : paid ⊆ m) (hr : q ⊆ rows) :
    R.Ledger P M f ρ m q Y S hc hs := by
  let old (T : Inspection (k := k) P M f ρ m q) :
      Inspection (k := k) P M f ρ paid rows :=
    { T with keep := T.keep.trans hr, longer := fun _ hx => T.longer (hp hx) }
  refine ⟨fun ν z h₁ h₂ => L.source ν z (h₁.trans hr) (fun _ hx => h₂ (hp hx)),?_,?_⟩
  · intro w
    obtain ⟨a,ha,h⟩ := L.primary w
    exact ⟨a,ha.restrict (List.Subset.refl _) hp hr,fun T => h (old T)⟩
  · intro j i w
    obtain ⟨a,ha,h⟩ := L.sparse j i w
    exact ⟨a,ha.restrict (List.Subset.refl _) hp hr,fun T => h (old T)⟩

include L in
theorem supplies :
    ∃ (a : List (Instruction α P.Index))
      (W : Install.Lookup P.layout.A (expand ρ) a X.m),
      (∀ w, R.kept P X.U.frame w →
        Nonempty (R.Selected P X.U.frame w (subdivision_pos s n) a W.phase)) ∧
      (∀ j i w, R.CellChoice P X.U.frame Y S hc hs W.phase j i w a) := by
  choose p hp pp using L.primary
  choose t ht pt using (fun j : R.Cell => L.sparse j.1 j.2.1 j.2.2)
  let a := Install.pool p ++ Install.pool t
  have ha : Funded P f ρ paid rows a :=
    Install.Funded.combine (Install.Funded.pooled.mpr hp) (Install.Funded.pooled.mpr ht)
  obtain ⟨W,hW⟩ := ha.restrict (List.Subset.refl _) X.longer X.keep
  refine ⟨a,W,fun w => pp w X a ?_ W hW,fun j i w => pt ⟨j,i,w⟩ X a ?_ W hW⟩
  · exact fun _ hi => List.mem_append.mpr (Or.inl ((Install.sublist p w).subset hi))
  · exact fun _ hi => List.mem_append.mpr (Or.inr ((Install.sublist t ⟨j,i,w⟩).subset hi))

end Ledger
end
end SFM.LiveProgress.Reset.Design
