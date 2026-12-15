module

public import SFM.PriorFrozenPacket

/-!
# Encoding the stored phases

Every shift tuple has an address, since the original product has full support.
A retained tuple can therefore be inserted into the same finite word format.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate RelativeGain BaseField FilterMesh FilterPilot
open Widths FiniteMenu FiniteMenu.Catalogue InformationCost InternalPrice RestrictionAudit
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Addr n → ℝ}
  {l : List (Addr n)} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : Global n} {D : Site ν f M.target l ρ P.layout}
  (U : D.Measurements r (scale P k)) (Y : R.Plans P) (S : Sparse.Subdivision s b)



variable (hm : M.Sized)

def encodeStored (x : R.Cell) (a : R.Word x.1 x.2.1) : Fin M.letters :=
  (R.words P x.1 x.2.1 S hm).codes.encode ⟨a,by
    apply Fintype.mem_piFinset.mpr
    exact fun _ => mem_univ _⟩

theorem decodeStored (x : R.Cell) (a : R.Word x.1 x.2.1) :
    (R.words P x.1 x.2.1 S hm).codes.decode (R.encodeStored P S hm x a) = a := by
  unfold encodeStored
  rw [Lottery.decode_encode]

namespace Launches
variable {R P U Y S} (B : R.Launches P U Y S)
  (Q : ∀ x : R.Cell, Option (R.Word x.1 x.2.1))

def freeze (x : R.Cell) : Option (Fin M.letters) :=
  (Q x).map (R.encodeStored P S B.sized x)

theorem usable_freeze (h : ∀ x a, Q x = some a → ∀ o ∈ ν.support,
    R.missed P U.frame x.1 x.2.1 x.2.2 b o a = 0) :
    B.usable (B.freeze Q) := by
  intro x c hc o ho
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hc
  change ¬ R.missed P U.frame x.1 x.2.1 x.2.2 b o
    ((R.words P x.1 x.2.1 S B.sized).codes.decode _) ≠ 0
  rw [decodeStored]
  exact not_not.mpr (h x a ha o ho)

theorem decode_freeze {v : R.Cell → Fin M.letters} (fixed : Batch.fixed (B.freeze Q) v)
    {x : R.Cell} {a : R.Word x.1 x.2.1} (ha : Q x = some a) :
    R.decodedOld P S B.sized v x = a := by
  have hc : B.freeze Q x = some (R.encodeStored P S B.sized x a) := by
    rw [freeze, ha, Option.map_some]
  rw [decodedOld, fixed _ _ hc, decodeStored]

end Launches
end
end SFM.LiveProgress.Reset.Design
