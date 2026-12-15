module

public import SFM.PriorFrozenPacket

/-!
# Calibrating against the stored shifts

The continuation depends on the word. It is the same continuation
at each word, including those assigned zero probability under the
previous law.
-/

@[expose] public section
namespace SFM.FiniteMenu.Packet
open Finset SlabSlack
open scoped Classical
noncomputable section

variable {n s t : ℕ} {M : Global n} {X Ω : Type} {ν : Law Ω}
    (P Q : Packet M ν X s) {Y : X → Type} (D : ∀ x, Packet M ν (Y x) t)

theorem bad_after (h : P.bad = Q.bad) : (P.attach D).bad = (Q.attach D).bad := by
  funext x i
  change (P.bad x.1 i ∨ _) = (Q.bad x.1 i ∨ _)
  rw [h]

theorem before {z : Σ x, Y x} (hz : z ∈ (P.attach D).law.support) :
    z.1 ∈ P.law.support :=
  (mem_sigma.mp hz).1

end
end SFM.FiniteMenu.Packet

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


namespace Launches

variable {R P U Y S} {amount : ℝ} (B : R.Launches P U Y S)
    {old : R.Cell → Option (Fin M.letters)}

variable (h : B.usable old)
variable (Z : R.Invoice P U amount)

def renew : Packet M ν (R.PilotCode P U) (R.wordSize P U + n) :=
  (B.patched h).calibrated (A := P.layout.A) (proj := expand ρ)
    (x := f) (off := fun o => f o (expand ρ ∅)) Z.fits
    (Sparse.reference P.layout (le_refl _)).disjoint
    (fun o ho => submodular ρ (D.legal o ho))
    (by have := Sparse.SceneScale.large R.size; omega) Z.size

theorem renew_bad : (B.renew h Z).bad = (B.complete Z).bad :=
  Packet.bad_after (B.patched h) B.trials
    (fun z => (Z.fits z).packet (A := P.layout.A) (proj := expand ρ)
      (x := f) (off := fun o => f o (expand ρ ∅))
      (Sparse.reference P.layout (le_refl _)).disjoint
      (fun o ho => submodular ρ (D.legal o ho))
      (by have := Sparse.SceneScale.large R.size; omega) (Z.size z)) (B.unchanged h)

theorem renew_keeps {z : R.PilotCode P U} (hz : z ∈ (B.renew h Z).law.support) :
    Batch.fixed old z.1.2.1 :=
  B.agrees h (Packet.before (B.patched h)
    (fun w => (Z.fits w).packet (A := P.layout.A) (proj := expand ρ)
      (x := f) (off := fun o => f o (expand ρ ∅))
      (Sparse.reference P.layout (le_refl _)).disjoint
      (fun o ho => submodular ρ (D.legal o ho))
      (by have := Sparse.SceneScale.large R.size; omega) (Z.size w)) (z := z) hz)

theorem renew_risk (hs : Large s n) (he : Fintype.card (Entries V κ n) ≤ overhead n ^ 16)
    (o : Ω) (ho : o ∈ ν.support) :
    (B.renew h Z).law.mean (fun w => if (B.complete Z).bad w o then 1 else 0) ≤
      Parameters.reserve n / 4 := by
  rw [← B.renew_bad h Z]
  exact ((B.renew h Z).rate _ ho).trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (R.word_count P U hs he)) (Parameters.error_nn _)).trans
      (by rw [Nat.cast_pow]; exact Parameters.pilot_tail hs.two))

end Launches
end
end SFM.LiveProgress.Reset.Design

