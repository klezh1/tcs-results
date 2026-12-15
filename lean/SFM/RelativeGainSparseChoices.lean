module

public import SFM.RelativeGainSparseReceipt
public import SFM.SparseCellChoice

/-!
# Choosing the sparse tickets before measuring the charge

The packet supplies a common pilot phase and one admissible ticket at
each row. First recover the decisions on the actual posterior. Only
afterward can we compute the measured total for these same tickets.
The witness of winning is independent of the total and transport cap.
-/

@[expose] public section
namespace SFM.Prior.Control.Receipts
open Finset InformationCost LiveProgress RestrictionAudit LiveProgress.Reset
open CenterUpdate InternalPrice BaseField
open scoped Classical
noncomputable section

variable {n T d : ℕ} {s : Budget.Scale}
    {Ω β σ V κ : Type} [Fintype Ω] [Fintype σ] [Fintype V] [Fintype κ]
    [DecidableEq V] [LinearOrder β] {J : Ground n → Type}
    {M : FiniteMenu.Global n} {x : Ω → {f : SetAt n → ℝ // IsSubmodular f}}
    (B : Type) [Fintype B] {u : Node T Ω J} {hu : u.positive}
    {g : Ground n} {E : Epoch g Ω} {ha : E.admitted (u.rows hu) s}
    {H : Current s V Ω σ κ} {k : κ} {R : Design H k n d}
    {P : H.Active (Fin E.restriction.size)} {r : Fin E.restriction.size ↪ β}
    {C : Site.Reached (supported (u.rows hu) E.keep (E.retained_pos _ s ha))
      (fun a => (x a).val) M.target u.paid E.restriction P.layout}
    {U : C.site.Measurements r (Design.scale P k)} {Y : R.Plans P}
    (D : Receipts M x u hu E R P Y)

open Sparse.Parity

variable {b : ℕ} (S : Sparse.Subdivision s b)
    (hd : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1)
    (hs : Fintype.card (Fin E.restriction.size) ≤ n)

def Installed (U : C.site.Measurements r (Design.scale P k)) (Y : R.Plans P) : Prop :=
  ∃ a : List (Instruction (Fin E.restriction.size) P.Index),
    ∃ L : Install.Lookup P.layout.A (expand E.restriction.labels) a u.paid,
      ∀ j i w, R.CellChoice P U.frame Y S hd hs L.phase j i w a

def Winning (Q : Strips.Decisions U.frame Y) : Prop :=
  ∃ a : List (Instruction (Fin E.restriction.size) P.Index),
    ∃ L : Install.Lookup P.layout.A (expand E.restriction.labels) a u.paid,
      ∃ y t : R.Choices, ∀ j i,
        (∀ w, 0 < (R.windows P U.frame Y Q j i).prob w →
          (R.sparseJob P U.frame Y Q j i S hd hs (y j i) (t j i) w).T.acts ⊆ a) ∧
        ∀ o ∈ U.frame.ν.support, ∀ w,
          R.Winner P U.frame Y Q j i S hd hs (y j i) (t j i) L.phase w o

include D in
theorem select (hM : M.Sized) (hi : Installed (R := R) (ha := ha) S hd hs U Y) :
    ∃ Q : Strips.Decisions U.frame Y, Winning (R := R) (ha := ha) (U := U) S hd hs Q := by
  obtain ⟨a,L,hh⟩ := hi
  have he (o) (ho : o ∈ U.frame.ν.support) :
      ∃ off, (U.frame.V o).f = fun B => (x o).val (expand E.restriction.labels B) - off :=
    ⟨_,U.table o ho⟩
  have hq := R.select_rows (proj := expand E.restriction.labels) P U.frame Y S hM hd hs
    L.phase C.site.reply
    D.paid (List.Subset.refl _) he hh
  exact ⟨hq.choose,a,L,hq.choose_spec⟩

end
end SFM.Prior.Control.Receipts
