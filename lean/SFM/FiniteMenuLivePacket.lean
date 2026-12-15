module

public import SFM.FiniteMenuLiveWords

/-!
# The comparison addresses at the front of one station

After seeing the replies on the front a station chooses the lists for
each possible word. The law for the calibration phase can depend on that
word. Its failure bound is pointwise in each surviving row of the front.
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

abbrev PilotCode := Packet.Code (R.PilotWord P U) M

structure Invoice (amount : ℝ) where
  pool : R.PilotWord P U → List (Instruction α P.Index)
  fixed : R.PilotWord P U → List (Addr n)
  fits : ∀ w, Schedule.Fits (pool w) M
  size : ∀ w, (pool w).length ≤ n
  price : ∀ w, ((fixed w).length:ℝ) + (Schedule.cost (pool w) n:ℝ) ≤ amount

variable {R P U Y S} {amount : ℝ} (B : R.Launches P U Y S) (Z : R.Invoice P U amount)

namespace Invoice

def asks (z : R.PilotCode P U) : List (Addr n) :=
  Packet.reads P.layout.A (expand ρ) Z.fits Z.fixed z

theorem cost (z : R.PilotCode P U) : ((Z.asks z).length:ℝ) ≤ amount := by
  rw [asks,Packet.count,Nat.cast_add]
  exact Z.price z.1

end Invoice

namespace Launches

def complete : Packet M ν (R.PilotCode P U) (R.wordSize P U + n) :=
  B.trials.calibrated (A := P.layout.A) (proj := expand ρ)
    (x := f) (off := fun o => f o (expand ρ ∅)) Z.fits
    (Sparse.reference P.layout (le_refl _)).disjoint
    (fun o ho => submodular ρ (D.legal o ho))
    (by have := Sparse.SceneScale.large R.size; omega) Z.size

theorem risk (h : Large s n) (he : Fintype.card (Entries V κ n) ≤ overhead n ^ 16)
    (o : Ω) (ho : o ∈ ν.support) :
    (B.complete Z).law.mean (fun w => if (B.complete Z).bad w o then 1 else 0) ≤
      Parameters.reserve n / 4 :=
  ((B.complete Z).rate _ ho).trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (R.word_count P U h he)) (Parameters.error_nn _)).trans
      (by rw [Nat.cast_pow]; exact Parameters.pilot_tail h.two))

theorem equipped (z : R.PilotCode P U) {μ : SlabSlack.Law Ω} {m : List (Addr n)}
    (hp : Z.asks z ⊆ m) (reply : Reply μ f M.target m)
    (hs : ∀ o ∈ μ.support, ¬ (B.complete Z).bad z o) :
    Z.fixed z.1 ⊆ m ∧ (∀ o ∈ μ.support, ¬B.trials.bad z.1 o) ∧
    ∃ T : Install.Lookup P.layout.A (expand ρ) (Z.pool z.1) m,
      ∀ o ∈ μ.support, ∀ I : Instruction α P.Index, I.anchor ∈ Z.pool z.1 →
        I.cost P.layout.A (table ρ (f o)) (T.phase I) ≤ I.target P.layout.A (table ρ (f o)) :=
  Packet.lookup (A := P.layout.A) (proj := expand ρ)
    (x := f) (off := fun o => f o (expand ρ ∅)) B.trials Z.fits
    (Sparse.reference P.layout (le_refl _)).disjoint
    (fun o ho => submodular ρ (D.legal o ho))
    (by have := Sparse.SceneScale.large R.size; omega) Z.size Z.fixed z hp reply hs

end Launches
end
end SFM.LiveProgress.Reset.Design
